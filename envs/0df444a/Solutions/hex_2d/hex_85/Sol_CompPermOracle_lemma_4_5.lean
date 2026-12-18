-- Prove2me | solution 1 for CompPermOracle.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:14:40.12948+00:00
-- url     : https://prove2.me/submissions/2fcbcf12-55ac-44ed-8549-904cda3c7ecc

import Mathlib
import Definitions.hex_91.hex_e1.Def_CompPermOracle_opTensor
import Definitions.hex_da.hex_fa.Def_CompPermOracle_PartialPerm
import Definitions.hex_40.hex_32.Def_CompPermOracle_swapOp
import Definitions.hex_79.hex_42.Def_CompPermOracle_cpO
import Definitions.hex_0d.hex_ed.Def_CompPermOracle_Levels
import Definitions.hex_01.hex_51.Def_CompPermOracle_Alg

open CompPermOracle

namespace L45Aux

open CompPermOracle

/-! ### Basic vector calculus on `Hil X` -/

lemma sum_apply' {X ι : Type*} (s : Finset ι) (f : ι → Hil X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

lemma ket_apply {X : Type*} [DecidableEq X] (x y : X) :
    (ket x : Hil X) y = if y = x then 1 else 0 := by
  simp [ket, EuclideanSpace.single, PiLp.single_apply]

lemma inner_ket_left {X : Type*} [Fintype X] [DecidableEq X] (x : X) (w : Hil X) :
    inner ℂ (ket x) w = w x := by
  simp [ket, EuclideanSpace.inner_single_left]

lemma ketBra_apply {X Y : Type*} [Fintype X] [Fintype Y] (u : Hil Y) (v w : Hil X) :
    ketBra u v w = inner ℂ v w • u := by
  simp [ketBra]

lemma eq_sum_ket {X : Type*} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ a, v a • ket a := by
  ext x
  rw [sum_apply']
  simp [ket_apply]

lemma apply_toLp {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (S : Hil X →L[ℂ] Hil Y) (f : X → ℂ) (b : Y) :
    S (WithLp.toLp 2 f) b = ∑ a, f a * S (ket a) b := by
  conv_lhs => rw [eq_sum_ket (WithLp.toLp 2 f)]
  rw [map_sum, sum_apply']
  simp [PiLp.toLp_apply]

lemma opTensor_apply {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (T : Hil X →L[ℂ] Hil Y)
    (v : Hil (A × X)) (b : B) (y : Y) :
    opTensor S T v (b, y) = ∑ p : A × X, v p * (S (ket p.1) b * T (ket p.2) y) := by
  rw [opTensor, ContinuousLinearMap.sum_apply, sum_apply']
  apply Finset.sum_congr rfl
  intro p _
  rw [ketBra_apply, inner_ket_left, PiLp.smul_apply, ketTensor, PiLp.toLp_apply, smul_eq_mul]

/-- The slice of `(S ⊗ T) v` at `b` is `∑_a ⟨b|S|a⟩ · T(v_a)`. -/
lemma regSlice_opTensor {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (T : Hil X →L[ℂ] Hil Y)
    (v : Hil (A × X)) (b : B) :
    regSlice (opTensor S T v) b = ∑ a, S (ket a) b • T (regSlice v a) := by
  ext y
  rw [regSlice, PiLp.toLp_apply, opTensor_apply, sum_apply', Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [PiLp.smul_apply, smul_eq_mul, regSlice, apply_toLp T, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma regSlice_add {C R : Type} (u v : Hil (C × R)) (c : C) :
    regSlice (u + v) c = regSlice u c + regSlice v c := by
  ext r; simp [regSlice]

lemma regSlice_sum {C R : Type} {ι : Type*} (s : Finset ι) (f : ι → Hil (C × R)) (c : C) :
    regSlice (∑ i ∈ s, f i) c = ∑ i ∈ s, regSlice (f i) c := by
  ext r
  simp only [regSlice, PiLp.toLp_apply]
  rw [sum_apply', sum_apply']

lemma controlled_apply {C A B : Type*} [Fintype C] [Fintype A] [Fintype B]
    [DecidableEq C] [DecidableEq A] (op : C → Hil A →L[ℂ] Hil B)
    (v : Hil (C × A)) (c : C) (b : B) :
    controlled op v (c, b) = op c (WithLp.toLp 2 fun a => v (c, a)) b := by
  rw [controlled, ContinuousLinearMap.sum_apply, sum_apply', apply_toLp]
  simp only [opTensor_apply, Fintype.sum_prod_type, ketBra_apply, inner_ket_left, PiLp.smul_apply,
    ket_apply, smul_eq_mul]
  simp

/-! ### Partial permutations -/

variable {N : ℕ}

lemma addPair_apply_self (f : PartialPerm N) (x y : Fin N) (hx : f x = none)
    (hy : f.symm y = none) : addPair f x y x = some y := by
  simp [addPair, hx, hy]

lemma addPair_apply_ne (f : PartialPerm N) (x y : Fin N) (hx : f x = none)
    (hy : f.symm y = none) (u : Fin N) (hu : u ≠ x) : addPair f x y u = f u := by
  simp [addPair, hx, hy, hu]

lemma size_addPair (f : PartialPerm N) (x y : Fin N) (hx : f x = none)
    (hy : f.symm y = none) : size (addPair f x y) = size f + 1 := by
  unfold size
  have hset : (Finset.univ.filter fun u => ¬ NotInDom (addPair f x y) u) =
      insert x (Finset.univ.filter fun u => ¬ NotInDom f u) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    unfold NotInDom
    by_cases hu : u = x
    · subst hu; simp [addPair_apply_self f u y hx hy]
    · rw [addPair_apply_ne f x y hx hy u hu]; simp [hu]
  rw [hset, Finset.card_insert_of_notMem]
  intro hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2 hx

/-! ### Completion states and the assertion projector -/

/-- The unnormalised completion sum `∑_{φ ∈ T_f} |φ⟩`. -/
noncomputable def Ssum (f : PartialPerm N) : Hil (Equiv.Perm (Fin N)) :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Equiv.Perm (Fin N) => ∀ x y, f x = some y → φ x = y), ket φ

lemma completion_eq (f : PartialPerm N) :
    completion f = ((Real.sqrt ((N - size f).factorial : ℝ))⁻¹ : ℂ) • Ssum f := rfl

lemma Ssum_mem_Hle (f : PartialPerm N) (r : ℕ) (hf : size f ≤ r) : Ssum f ∈ Hle N r := by
  have hc : ((Real.sqrt ((N - size f).factorial : ℝ))⁻¹ : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt ((N - size f).factorial : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)
    exact inv_ne_zero (by exact_mod_cast this.ne')
  have h1 : completion f ∈ Hle N r := Submodule.subset_span ⟨f, hf, rfl⟩
  rw [completion_eq] at h1
  have := (Submodule.smul_mem_iff _ hc).mp h1
  exact this

lemma assertP_ket (x y : Fin N) (ψ : Equiv.Perm (Fin N)) :
    assertP x y (ket ψ) = if ψ x = y then ket ψ else 0 := by
  rw [assertP, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply, ite_smul, one_smul, zero_smul]
  simp [Finset.sum_ite_eq', Finset.mem_filter]

lemma assertP_Ssum (x y : Fin N) (f : PartialPerm N) :
    assertP x y (Ssum f) = ∑ φ ∈ (Finset.univ.filter
      (fun φ : Equiv.Perm (Fin N) => ∀ u v, f u = some v → φ u = v)).filter (fun φ => φ x = y),
        ket φ := by
  rw [Ssum, map_sum]
  simp only [assertP_ket]
  rw [← Finset.sum_filter]

lemma assertP_Ssum_mem (x y : Fin N) (f : PartialPerm N) (r : ℕ) (hf : size f ≤ r) :
    assertP x y (Ssum f) ∈ Hle N (r + 1) := by
  rw [assertP_Ssum]
  by_cases h1 : f x = some y
  · -- the filter is all of `T_f`
    have e : (Finset.univ.filter
        (fun φ : Equiv.Perm (Fin N) => ∀ u v, f u = some v → φ u = v)).filter (fun φ => φ x = y) =
        Finset.univ.filter (fun φ : Equiv.Perm (Fin N) => ∀ u v, f u = some v → φ u = v) := by
      apply Finset.filter_true_of_mem
      intro φ hφ
      exact (Finset.mem_filter.mp hφ).2 x y h1
    rw [e]
    exact Ssum_mem_Hle f (r + 1) (by omega)
  · by_cases h2 : f x = none ∧ f.symm y = none
    · -- the filter is `T_{f[x ↦ y]}`
      have e : (Finset.univ.filter
          (fun φ : Equiv.Perm (Fin N) => ∀ u v, f u = some v → φ u = v)).filter
            (fun φ => φ x = y) =
          Finset.univ.filter (fun φ : Equiv.Perm (Fin N) =>
            ∀ u v, addPair f x y u = some v → φ u = v) := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hφ, hx⟩ u v huv
          by_cases hu : u = x
          · subst hu
            rw [addPair_apply_self f u y h2.1 h2.2] at huv
            rw [hx]; exact Option.some.inj huv
          · rw [addPair_apply_ne f x y h2.1 h2.2 u hu] at huv
            exact hφ u v huv
        · intro hφ
          refine ⟨fun u v huv => ?_, hφ x y (addPair_apply_self f x y h2.1 h2.2)⟩
          by_cases hu : u = x
          · subst hu; rw [h2.1] at huv; exact absurd huv (by simp)
          · exact hφ u v (by rw [addPair_apply_ne f x y h2.1 h2.2 u hu]; exact huv)
      rw [e]
      exact Ssum_mem_Hle (addPair f x y) (r + 1) (by rw [size_addPair f x y h2.1 h2.2]; omega)
    · -- the filter is empty
      have e : (Finset.univ.filter
          (fun φ : Equiv.Perm (Fin N) => ∀ u v, f u = some v → φ u = v)).filter
            (fun φ => φ x = y) = ∅ := by
        apply Finset.filter_false_of_mem
        intro φ hφ hx
        have hφ' := (Finset.mem_filter.mp hφ).2
        rcases hfx : f x with _ | y'
        · -- `x ∉ dom f`, so `y ∈ im f`
          have hy : f.symm y ≠ none := fun h => h2 ⟨hfx, h⟩
          obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp hy
          have hfx' : f x' = some y := (f.eq_some_iff).mp hx'
          have := hφ' x' y hfx'
          have hxx : x' = x := φ.injective (this.trans hx.symm)
          rw [hxx, hfx] at hfx'
          exact absurd hfx' (by simp)
        · have := hφ' x y' hfx
          apply h1
          rw [hfx, ← this, hx]
      rw [e, Finset.sum_empty]
      exact Submodule.zero_mem _

lemma Hle_mono {r s : ℕ} (h : r ≤ s) : Hle N r ≤ Hle N s := by
  apply Submodule.span_mono
  rintro v ⟨f, hf, rfl⟩
  exact ⟨f, hf.trans h, rfl⟩

/-- `Q_{x,y}` maps `ℋ_{≤r}` into `ℋ_{≤r+1}`. -/
lemma assertP_Hle (x y : Fin N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) (hψ : ψ ∈ Hle N r) :
    assertP x y ψ ∈ Hle N (r + 1) := by
  have hle : Hle N r ≤ (Hle N (r + 1)).comap (assertP x y : Hil (Equiv.Perm (Fin N)) →ₗ[ℂ] _) := by
    apply Submodule.span_le.mpr
    rintro v ⟨f, hf, rfl⟩
    show assertP x y (completion f) ∈ Hle N (r + 1)
    rw [completion_eq, map_smul]
    exact Submodule.smul_mem _ _ (assertP_Ssum_mem x y f r hf)
  exact hle hψ

/-- `Q_{x,y}` is self-adjoint. -/
lemma assertP_inner (x y : Fin N) (v w : Hil (Equiv.Perm (Fin N))) :
    inner ℂ (assertP x y v) w = inner ℂ v (assertP x y w) := by
  rw [assertP, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro φ _
  rw [ketBra_apply, ketBra_apply, inner_smul_left, inner_smul_right, inner_ket_left, inner_ket_left,
    ← inner_conj_symm v (ket φ), inner_ket_left]
  ring

/-! ### Orthogonal decomposition -/

lemma three_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (K₀ K₁ K₂ K₃ : Submodule ℂ E) (h01 : K₀ ≤ K₁) (h12 : K₁ ≤ K₂) (h23 : K₂ ≤ K₃)
    (v : E) (hv3 : v ∈ K₃) (hv0 : v ∈ K₀ᗮ) :
    v ∈ (K₁ ⊓ K₀ᗮ) ⊔ (K₂ ⊓ K₁ᗮ) ⊔ (K₃ ⊓ K₂ᗮ) := by
  have hv : v = K₁.starProjection v + (K₂.starProjection v - K₁.starProjection v) +
      (v - K₂.starProjection v) := by abel
  have ha1 : K₁.starProjection v ∈ K₁ := Submodule.starProjection_apply_mem _ _
  have ha0 : K₁.starProjection v ∈ K₀ᗮ := by
    have h1 : v - K₁.starProjection v ∈ K₁ᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have h2 : v - K₁.starProjection v ∈ K₀ᗮ := Submodule.orthogonal_le h01 h1
    have h3 := Submodule.sub_mem _ hv0 h2
    simpa using h3
  have hb2 : K₂.starProjection v - K₁.starProjection v ∈ K₂ :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) (h12 ha1)
  have hb1 : K₂.starProjection v - K₁.starProjection v ∈ K₁ᗮ := by
    have e : K₁.starProjection v = K₁.starProjection (K₂.starProjection v) := by
      rw [← ContinuousLinearMap.comp_apply, Submodule.starProjection_comp_starProjection_of_le h12]
    rw [e]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hc3 : v - K₂.starProjection v ∈ K₃ :=
    Submodule.sub_mem _ hv3 (h23 (Submodule.starProjection_apply_mem _ _))
  have hc2 : v - K₂.starProjection v ∈ K₂ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  rw [hv]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨ha1, ha0⟩))
    (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨hb2, hb1⟩)))
    (Submodule.mem_sup_right ⟨hc3, hc2⟩)

/-- Part 1: `Q_{x,y} ℋ_r ⊆ ℋ_{r−1} ⊕ ℋ_r ⊕ ℋ_{r+1}`. -/
lemma part1 (x y : Fin N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) (hψ : ψ ∈ Hlevel N r) :
    assertP x y ψ ∈ HlevelBelow N r ⊔ Hlevel N r ⊔ Hlevel N (r + 1) := by
  rcases r with _ | _ | s
  · -- r = 0
    have hQ : assertP x y ψ ∈ Hle N 1 := assertP_Hle x y 0 ψ hψ
    have := three_step ⊥ ⊥ (Hle N 0) (Hle N 1) le_rfl bot_le (Hle_mono (by omega)) _ hQ
      (by simp)
    simp only [Submodule.bot_orthogonal_eq_top, inf_top_eq] at this
    simpa [HlevelBelow, Hlevel] using this
  · -- r = 1
    have hψ1 : ψ ∈ Hle N 1 := hψ.1
    have hQ : assertP x y ψ ∈ Hle N 2 := assertP_Hle x y 1 ψ hψ1
    have := three_step ⊥ (Hle N 0) (Hle N 1) (Hle N 2) bot_le (Hle_mono (by omega))
      (Hle_mono (by omega)) _ hQ (by simp)
    simp only [Submodule.bot_orthogonal_eq_top, inf_top_eq] at this
    simpa [HlevelBelow, Hlevel] using this
  · -- r = s + 2
    have hψ1 : ψ ∈ Hle N (s + 2) := hψ.1
    have hψ2 : ψ ∈ (Hle N (s + 1))ᗮ := hψ.2
    have hQ : assertP x y ψ ∈ Hle N (s + 3) := assertP_Hle x y (s + 2) ψ hψ1
    have hQ0 : assertP x y ψ ∈ (Hle N s)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [← assertP_inner]
      exact (Submodule.mem_orthogonal _ _).mp hψ2 _ (assertP_Hle x y s u hu)
    have := three_step (Hle N s) (Hle N (s + 1)) (Hle N (s + 2)) (Hle N (s + 3))
      (Hle_mono (by omega)) (Hle_mono (by omega)) (Hle_mono (by omega)) _ hQ hQ0
    simpa [HlevelBelow, Hlevel] using this

/-! ### Part 4: the purified computation stays in `ℋ_{≤j}` -/

lemma size_bot : size (⊥ : PartialPerm N) = 0 := by
  unfold size
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  exact h (by simp [NotInDom])

lemma uniformPerm_mem : uniformPerm N ∈ Hle N 0 := by
  have hfilter : (Finset.univ.filter fun φ : Equiv.Perm (Fin N) =>
      ∀ x y, (⊥ : PartialPerm N) x = some y → φ x = y) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro φ _ x y h
    simp at h
  have h : completion (⊥ : PartialPerm N) = uniformPerm N := by
    rw [completion, uniformPerm, size_bot, hfilter, Nat.sub_zero]
  rw [← h]
  exact Submodule.subset_span ⟨⊥, by rw [size_bot], rfl⟩

lemma regSlice_oracleStep_mem {W : Type} [Fintype W] [DecidableEq W] (j : ℕ)
    (Ψ : Hil (Acc N W × Equiv.Perm (Fin N)))
    (hΨ : ∀ c, regSlice Ψ c ∈ Hle N j) (c : Acc N W) :
    regSlice (oracleStep (fun d => if d then purPInvCtl else purPCtl) Ψ) c ∈ Hle N (j + 1) := by
  obtain ⟨d, x, a, w⟩ := c
  set u : Hil (Ans N × Equiv.Perm (Fin N)) :=
    WithLp.toLp 2 fun q => Ψ ((d, x, q.1, w), q.2) with hudef
  have hu : ∀ a', regSlice u a' = regSlice Ψ (d, x, a', w) := by
    intro a'
    ext φ
    simp [regSlice, hudef]
  cases d
  · have e : regSlice (oracleStep (fun d => if d then purPInvCtl else purPCtl) Ψ)
        (false, x, a, w) = regSlice (purP x u) a := by
      ext φ
      simp only [regSlice, PiLp.toLp_apply, oracleStep, Bool.false_eq_true, if_false]
      rw [purPCtl, controlled_apply]
    rw [e, purP, ContinuousLinearMap.sum_apply, regSlice_sum]
    apply Submodule.sum_mem
    intro y _
    rw [regSlice_opTensor]
    apply Submodule.sum_mem
    intro a' _
    apply Submodule.smul_mem
    rw [hu]
    exact assertP_Hle x y j _ (hΨ _)
  · have e : regSlice (oracleStep (fun d => if d then purPInvCtl else purPCtl) Ψ)
        (true, x, a, w) = regSlice (purPInv x u) a := by
      ext φ
      simp only [regSlice, PiLp.toLp_apply, oracleStep, if_true]
      rw [purPInvCtl, controlled_apply]
    rw [e, purPInv, ContinuousLinearMap.sum_apply, regSlice_sum]
    apply Submodule.sum_mem
    intro x' _
    rw [regSlice_opTensor]
    apply Submodule.sum_mem
    intro a' _
    apply Submodule.smul_mem
    rw [hu]
    exact assertP_Hle x' x j _ (hΨ _)

lemma part4 {W : Type} [Fintype W] [DecidableEq W] (A : Alg N W) (j : ℕ) (c : Acc N W) :
    regSlice (purifiedState A j) c ∈ Hle N j := by
  induction j generalizing c with
  | zero =>
    have e : regSlice (purifiedState A 0) c = A.init c • uniformPerm N := by
      ext φ
      simp [regSlice, purifiedState, oracleRun, ketTensor]
    rw [e]
    exact Submodule.smul_mem _ _ uniformPerm_mem
  | succ j ih =>
    show regSlice (opTensor (A.Uop j) (1 : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N)))
      (oracleStep (fun d => if d then purPInvCtl else purPCtl) (purifiedState A j))) c ∈
        Hle N (j + 1)
    rw [regSlice_opTensor]
    apply Submodule.sum_mem
    intro c' _
    apply Submodule.smul_mem
    rw [ContinuousLinearMap.one_apply]
    exact regSlice_oracleStep_mem j _ ih c'

/-! ### Parts 2 and 3: the compressed oracle on `ℒ` -/

/-- The span of the kets of the partial permutations satisfying `P`. -/
noncomputable def spanP (P : PartialPerm N → Prop) : Submodule ℂ (Hil (PartialPerm N)) :=
  Submodule.span ℂ {v | ∃ f, P f ∧ v = ket f}

lemma support_zero (P : PartialPerm N → Prop) (a : Hil (PartialPerm N)) (ha : a ∈ spanP P)
    (g : PartialPerm N) (hg : ¬ P g) : a g = 0 := by
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    rw [ket_apply, if_neg]
    rintro rfl
    exact hg hf
  | zero => simp
  | add u w _ _ hu hw => simp [hu, hw]
  | smul c u _ hu => simp [hu]

lemma inner_eq_zero_of_disjoint (P Q : PartialPerm N → Prop) (hPQ : ∀ f, Q f → ¬ P f)
    (u a : Hil (PartialPerm N)) (hu : u ∈ spanP Q) (ha : a ∈ spanP P) : inner ℂ u a = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro f _
  by_cases hQ : Q f
  · rw [support_zero P a ha f (hPQ f hQ)]; simp
  · rw [support_zero Q u hu f hQ]; simp

lemma diagOp_mem (P : PartialPerm N → Prop) (F : Finset (PartialPerm N)) (a : Hil (PartialPerm N))
    (ha : a ∈ spanP P) : (∑ f ∈ F, ketBra (ket f) (ket f)) a ∈ spanP P := by
  rw [ContinuousLinearMap.sum_apply]
  apply Submodule.sum_mem
  intro f _
  rw [ketBra_apply, inner_ket_left]
  by_cases hf : P f
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)
  · rw [support_zero P a ha f hf, zero_smul]; exact Submodule.zero_mem _

/-- Basis states of level `s` with `x` in the domain. -/
noncomputable abbrev InS (x : Fin N) (s : ℕ) := spanP (fun f : PartialPerm N => size f = s ∧ ¬ NotInDom f x)

/-- Basis states of level `s` with `x` not in the domain. -/
noncomputable abbrev OutS (x : Fin N) (s : ℕ) := spanP (fun f : PartialPerm N => size f = s ∧ NotInDom f x)

lemma compressU_apply (x : Fin N) (a : Hil (PartialPerm N)) :
    compressU x a = a - ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (ket h - plusState x h) a • (ket h - plusState x h) := by
  rw [compressU, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply]

lemma plusState_mem (x : Fin N) (h : PartialPerm N) (hh : NotInDom h x) :
    plusState x h ∈ InS x (size h + 1) := by
  rw [plusState]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro y hy
  have hy' : h.symm y = none := (Finset.mem_filter.mp hy).2
  apply Submodule.subset_span
  refine ⟨addPair h x y, ⟨size_addPair h x y hh hy', ?_⟩, rfl⟩
  unfold NotInDom
  rw [addPair_apply_self h x y hh hy']
  simp

lemma compress_out (x : Fin N) (s : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ OutS x s) :
    compressU x a ∈ OutS x s ⊔ InS x (s + 1) := by
  rw [compressU_apply]
  apply Submodule.sub_mem _ (Submodule.mem_sup_left ha)
  apply Submodule.sum_mem
  intro h hh
  have hh' : NotInDom h x := (Finset.mem_filter.mp hh).2
  by_cases hs : size h = s
  · apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨h, ⟨hs, hh'⟩, rfl⟩)
    · exact Submodule.mem_sup_right (hs ▸ plusState_mem x h hh')
  · have h0 : inner ℂ (ket h - plusState x h) a = 0 := by
      rw [inner_sub_left, inner_ket_left, support_zero _ a ha h (fun hP => hs hP.1),
        inner_eq_zero_of_disjoint _ _ (fun f hQ hP => hQ.2 hP.2) _ _ (plusState_mem x h hh') ha,
        sub_zero]
    rw [h0, zero_smul]
    exact Submodule.zero_mem _

lemma compress_in (x : Fin N) (s : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ InS x (s + 1)) :
    compressU x a ∈ InS x (s + 1) ⊔ OutS x s := by
  rw [compressU_apply]
  apply Submodule.sub_mem _ (Submodule.mem_sup_left ha)
  apply Submodule.sum_mem
  intro h hh
  have hh' : NotInDom h x := (Finset.mem_filter.mp hh).2
  by_cases hs : size h = s
  · apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨h, ⟨hs, hh'⟩, rfl⟩)
    · exact Submodule.mem_sup_left (hs ▸ plusState_mem x h hh')
  · have h0 : inner ℂ (ket h - plusState x h) a = 0 := by
      rw [inner_sub_left, inner_ket_left, support_zero _ a ha h (fun hP => hP.2 hh'),
        inner_eq_zero_of_disjoint _ _ (fun f hQ hP => hs (by omega)) _ _
          (plusState_mem x h hh') ha, sub_zero]
    rw [h0, zero_smul]
    exact Submodule.zero_mem _

lemma assertL_out (x y : Fin N) (s : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ OutS x s) :
    assertL x y a = 0 := by
  rw [assertL, ContinuousLinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro f hf
  have hfx : f x = some y := (Finset.mem_filter.mp hf).2
  rw [ketBra_apply, inner_ket_left, support_zero _ a ha f, zero_smul]
  intro hP
  have h2 : f x = none := hP.2
  rw [h2] at hfx
  exact absurd hfx (by simp)

lemma assertL_in (x y : Fin N) (s : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ InS x s) :
    assertL x y a ∈ InS x s := by
  rw [assertL]
  exact diagOp_mem _ _ a ha

lemma compressU_adjoint (x : Fin N) :
    ContinuousLinearMap.adjoint (compressU x) = compressU x := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro a b
  rw [compressU_apply, compressU_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

lemma size_zero_notInDom (f : PartialPerm N) (hf : size f = 0) (x : Fin N) : NotInDom f x := by
  unfold size at hf
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hf
  have := hf (Finset.mem_univ x)
  exact not_not.mp this

lemma InS_zero_eq (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ InS x 0) : a = 0 := by
  ext g
  rw [support_zero _ a ha g (fun hP => hP.2 (size_zero_notInDom g hP.1 x))]
  rfl

lemma InS_le (x : Fin N) (s : ℕ) : InS x s ≤ Lsub N s :=
  Submodule.span_mono (by rintro v ⟨f, ⟨hf, _⟩, rfl⟩; exact ⟨f, hf, rfl⟩)

lemma OutS_le (x : Fin N) (s : ℕ) : OutS x s ≤ Lsub N s :=
  Submodule.span_mono (by rintro v ⟨f, ⟨hf, _⟩, rfl⟩; exact ⟨f, hf, rfl⟩)

lemma Lsub_le (x : Fin N) (s : ℕ) : Lsub N s ≤ InS x s ⊔ OutS x s := by
  apply Submodule.span_le.mpr
  rintro v ⟨f, hf, rfl⟩
  by_cases hx : NotInDom f x
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨f, ⟨hf, hx⟩, rfl⟩)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨f, ⟨hf, hx⟩, rfl⟩)

lemma part2 (x y : Fin N) (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Lsub N r) :
    compM x y a ∈ LsubBelow N r ⊔ Lsub N r ⊔ Lsub N (r + 1) := by
  obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.mp (Lsub_le x r ha)
  rw [map_add]
  apply Submodule.add_mem
  · rcases r with _ | t
    · rw [InS_zero_eq x a1 ha1, map_zero]
      exact Submodule.zero_mem _
    · rw [compM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        compressU_adjoint]
      obtain ⟨b1, hb1, b2, hb2, hb⟩ := Submodule.mem_sup.mp (compress_in x t a1 ha1)
      rw [← hb, map_add, assertL_out x y t b2 hb2, add_zero]
      have h2 := compress_in x t _ (assertL_in x y (t + 1) b1 hb1)
      have hle : InS x (t + 1) ⊔ OutS x t ≤ LsubBelow N (t + 1) ⊔ Lsub N (t + 1) ⊔
          Lsub N (t + 1 + 1) :=
        sup_le (le_sup_of_le_left (le_sup_of_le_right (InS_le x (t + 1))))
          (le_sup_of_le_left (le_sup_of_le_left (OutS_le x t)))
      exact hle h2
  · rw [compM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, compressU_adjoint]
    obtain ⟨b1, hb1, b2, hb2, hb⟩ := Submodule.mem_sup.mp (compress_out x r a2 ha2)
    rw [← hb, map_add, assertL_out x y r b1 hb1, zero_add]
    have h2 := compress_in x r _ (assertL_in x y (r + 1) b2 hb2)
    have hle : InS x (r + 1) ⊔ OutS x r ≤ LsubBelow N r ⊔ Lsub N r ⊔ Lsub N (r + 1) :=
      sup_le (le_sup_of_le_right (InS_le x (r + 1)))
        (le_sup_of_le_left (le_sup_of_le_right (OutS_le x r)))
    exact hle h2

lemma size_symm_le (f : PartialPerm N) : size f.symm ≤ size f := by
  unfold size
  apply Finset.card_le_card_of_injOn (fun v => (f.symm v).getD v)
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
    unfold NotInDom at hv ⊢
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hv
    simp only [hu, Option.getD_some]
    rw [(f.eq_some_iff).mp hu]
    simp
  · intro v hv v' hv' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv hv'
    unfold NotInDom at hv hv'
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hv
    obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hv'
    simp only [hu, hu', Option.getD_some] at he
    subst he
    have h1 := (f.eq_some_iff).mp hu
    have h2 := (f.eq_some_iff).mp hu'
    rw [h1] at h2
    exact Option.some.inj h2

lemma size_symm (f : PartialPerm N) : size f.symm = size f :=
  le_antisymm (size_symm_le f) (by simpa using size_symm_le f.symm)

lemma flipL_ket (f : PartialPerm N) : flipL (ket f) = ket f.symm := by
  rw [flipL, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply, ite_smul, one_smul, zero_smul]
  simp

lemma flipL_Lsub (s : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Lsub N s) : flipL a ∈ Lsub N s := by
  have hle : Lsub N s ≤ (Lsub N s).comap (flipL (N := N) : Hil (PartialPerm N) →ₗ[ℂ] _) := by
    apply Submodule.span_le.mpr
    rintro v ⟨f, hf, rfl⟩
    show flipL (ket f) ∈ Lsub N s
    rw [flipL_ket]
    exact Submodule.subset_span ⟨f.symm, by rw [size_symm]; exact hf, rfl⟩
  exact hle ha

lemma flipL_LsubBelow (s : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ LsubBelow N s) :
    flipL a ∈ LsubBelow N s := by
  rcases s with _ | t
  · simp only [LsubBelow, Submodule.mem_bot] at ha ⊢
    rw [ha, map_zero]
  · exact flipL_Lsub t a ha

lemma part3 (x y : Fin N) (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Lsub N r) :
    flipL (compM y x (flipL a)) ∈ LsubBelow N r ⊔ Lsub N r ⊔ Lsub N (r + 1) := by
  have h1 := part2 y x r (flipL a) (flipL_Lsub r a ha)
  obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp h1
  obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Submodule.mem_sup.mp hb
  rw [← hbc, ← hb12, map_add, map_add]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left (flipL_LsubBelow r b1 hb1)))
    (Submodule.mem_sup_left (Submodule.mem_sup_right (flipL_Lsub r b2 hb2))))
    (Submodule.mem_sup_right (flipL_Lsub (r + 1) c hc))

end L45Aux

open L45Aux in
theorem solution {N : ℕ} :
    (∀ (x y : Fin N) (r : ℕ), ∀ ψ ∈ Hlevel N r,
      assertP x y ψ ∈ HlevelBelow N r ⊔ Hlevel N r ⊔ Hlevel N (r + 1)) ∧
    (∀ (x y : Fin N) (r : ℕ), ∀ a ∈ Lsub N r,
      compM x y a ∈ LsubBelow N r ⊔ Lsub N r ⊔ Lsub N (r + 1)) ∧
    (∀ (x y : Fin N) (r : ℕ), ∀ a ∈ Lsub N r,
      flipL (compM y x (flipL a)) ∈ LsubBelow N r ⊔ Lsub N r ⊔ Lsub N (r + 1)) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (A : Alg N W) (j : ℕ) (c : Acc N W),
      regSlice (purifiedState A j) c ∈ Hle N j) := by
  refine ⟨fun x y r ψ hψ => part1 x y r ψ hψ, fun x y r a ha => part2 x y r a ha,
    fun x y r a ha => part3 x y r a ha, fun W _ _ A j c => part4 A j c⟩
