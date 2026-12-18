-- Prove2me | solution 1 for CompPermOracle.lemma_4_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:59:36.857061+00:00
-- url     : https://prove2.me/submissions/0da64b79-611e-42ac-881a-6f4e9a062849

import Mathlib
import Definitions.hex_91.hex_e1.Def_CompPermOracle_opTensor
import Definitions.hex_da.hex_fa.Def_CompPermOracle_PartialPerm
import Definitions.hex_40.hex_32.Def_CompPermOracle_swapOp
import Definitions.hex_79.hex_42.Def_CompPermOracle_cpO
import Definitions.hex_0d.hex_ed.Def_CompPermOracle_Levels
import Theorems.hex_2d.hex_85.Thm_CompPermOracle_lemma_4_5

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open CompPermOracle

namespace L412Aux

open CompPermOracle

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

/-- The unnormalised completion sum `∑_{φ ∈ T_f} |φ⟩`. -/
noncomputable def Ssum (f : PartialPerm N) : Hil (Equiv.Perm (Fin N)) :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Equiv.Perm (Fin N) => ∀ x y, f x = some y → φ x = y), ket φ

lemma completion_eq (f : PartialPerm N) :
    completion f = ((Real.sqrt ((N - size f).factorial : ℝ))⁻¹ : ℂ) • Ssum f := rfl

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

lemma compressU_apply (x : Fin N) (a : Hil (PartialPerm N)) :
    compressU x a = a - ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (ket h - plusState x h) a • (ket h - plusState x h) := by
  rw [compressU, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply]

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


/-! ### Completion sums -/

/-- The completion set `T_f`. -/
abbrev Tset (f : PartialPerm N) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (fun φ : Equiv.Perm (Fin N) => ∀ u v, f u = some v → φ u = v)

lemma Tfilter_addPair (f : PartialPerm N) (x y : Fin N) (hx : f x = none) (hy : f.symm y = none) :
    (Tset f).filter (fun φ => φ x = y) = Tset (addPair f x y) := by
  ext φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hφ, hxy⟩ u v huv
    by_cases hu : u = x
    · subst hu
      rw [addPair_apply_self f u y hx hy] at huv
      rw [hxy]; exact Option.some.inj huv
    · rw [addPair_apply_ne f x y hx hy u hu] at huv
      exact hφ u v huv
  · intro hφ
    refine ⟨fun u v huv => ?_, hφ x y (addPair_apply_self f x y hx hy)⟩
    by_cases hu : u = x
    · subst hu; rw [hx] at huv; exact absurd huv (by simp)
    · exact hφ u v (by rw [addPair_apply_ne f x y hx hy u hu]; exact huv)

lemma Tfilter_self (f : PartialPerm N) (x y : Fin N) (h : f x = some y) :
    (Tset f).filter (fun φ => φ x = y) = Tset f := by
  apply Finset.filter_true_of_mem
  intro φ hφ
  exact (Finset.mem_filter.mp hφ).2 x y h

lemma Tfilter_empty (f : PartialPerm N) (x y : Fin N) (h1 : f x ≠ some y)
    (h2 : ¬ (f x = none ∧ f.symm y = none)) :
    (Tset f).filter (fun φ => φ x = y) = ∅ := by
  apply Finset.filter_false_of_mem
  intro φ hφ hxy
  have hφ' := (Finset.mem_filter.mp hφ).2
  rcases hfx : f x with _ | y'
  · have hy : f.symm y ≠ none := fun h => h2 ⟨hfx, h⟩
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp hy
    have hfx' : f x' = some y := (f.eq_some_iff).mp hx'
    have := hφ' x' y hfx'
    have hxx : x' = x := φ.injective (this.trans hxy.symm)
    rw [hxx, hfx] at hfx'
    exact absurd hfx' (by simp)
  · have := hφ' x y' hfx
    apply h1
    rw [hfx, ← this, hxy]

lemma card_freeIm (h : PartialPerm N) : (freeIm h).card = N - size h := by
  have e1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (p := fun y => NotInIm h y)
  rw [Finset.card_univ, Fintype.card_fin] at e1
  have e2 : (Finset.univ.filter fun y => ¬ NotInIm h y).card = size h := by
    rw [← size_symm h]
    rfl
  unfold freeIm
  omega

lemma size_lt_of_notInDom (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) : size h < N := by
  unfold size
  calc (Finset.univ.filter fun u => ¬ NotInDom h u).card
      < (Finset.univ : Finset (Fin N)).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        have := hsub (Finset.mem_univ x)
        exact (Finset.mem_filter.mp this).2 hx
    _ = N := by simp

lemma image_mem_freeIm (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) (φ : Equiv.Perm (Fin N))
    (hφ : φ ∈ Tset h) : φ x ∈ freeIm h := by
  rw [freeIm, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  show h.symm (φ x) = none
  by_contra hne
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
  have hhu : h u = some (φ x) := (h.eq_some_iff).mp hu
  have := (Finset.mem_filter.mp hφ).2 u (φ x) hhu
  have hux : u = x := φ.injective this
  rw [hux] at hhu
  unfold NotInDom at hx
  rw [hx] at hhu
  exact absurd hhu (by simp)

lemma Ssum_partition (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) :
    Ssum h = ∑ b ∈ freeIm h, Ssum (addPair h x b) := by
  unfold Ssum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : Equiv.Perm (Fin N) => φ x)
    (t := freeIm h) (fun φ hφ => image_mem_freeIm h x hx φ hφ)]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' : h.symm b = none := (Finset.mem_filter.mp hb).2
  rw [Tfilter_addPair h x b hx hb']

lemma completion_partition (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) :
    ∑ b ∈ freeIm h, completion (addPair h x b) =
      ((Real.sqrt ((freeIm h).card : ℝ) : ℝ) : ℂ) • completion h := by
  have hs := size_lt_of_notInDom h x hx
  have hsz : ∀ b ∈ freeIm h, size (addPair h x b) = size h + 1 := fun b hb =>
    size_addPair h x b hx (Finset.mem_filter.mp hb).2
  have e1 : ∑ b ∈ freeIm h, completion (addPair h x b) =
      ((Real.sqrt ((N - (size h + 1)).factorial : ℝ))⁻¹ : ℂ) • Ssum h := by
    rw [Ssum_partition h x hx, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [completion_eq, hsz b hb]
  rw [e1, completion_eq, smul_smul, card_freeIm]
  congr 1
  obtain ⟨k, hk⟩ : ∃ k, N - size h = k + 1 := ⟨N - size h - 1, by omega⟩
  have hk' : N - (size h + 1) = k := by omega
  rw [hk, hk', Nat.factorial_succ]
  push_cast
  have h1 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.sqrt_mul h2.le]
  have h3 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have h4 : Real.sqrt ((k.factorial : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  push_cast
  have h3' : ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3
  have h4' : ((Real.sqrt ((k.factorial : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4
  field_simp

/-! ### Full synthesis -/

/-- Full synthesis `|f⟩ ↦ |T_f⟩` on all levels. -/
noncomputable def Esyn : Hil (PartialPerm N) →L[ℂ] Hil (Equiv.Perm (Fin N)) :=
  ∑ f, ketBra (completion f) (ket f)

lemma Esyn_apply (w : Hil (PartialPerm N)) : Esyn w = ∑ f, w f • completion f := by
  rw [Esyn, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left]

lemma Esyn_ket (g : PartialPerm N) : Esyn (ket g) = completion g := by
  rw [Esyn_apply]
  simp only [ket_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

lemma card_freeIm_pos (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) :
    (0 : ℝ) < (freeIm h).card := by
  rw [card_freeIm]
  have := size_lt_of_notInDom h x hx
  exact_mod_cast (by omega : 0 < N - size h)

lemma Esyn_plus (x : Fin N) (h : PartialPerm N) (hx : NotInDom h x) :
    Esyn (ket h - plusState x h) = 0 := by
  rw [map_sub, Esyn_ket, plusState, map_smul, map_sum]
  simp only [Esyn_ket]
  rw [completion_partition h x hx, smul_smul]
  have h' : ((Real.sqrt ((freeIm h).card : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (card_freeIm_pos h x hx)).ne'
  have : ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ * ((Real.sqrt ((freeIm h).card : ℝ) : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ h'
  rw [this, one_smul, sub_self]

lemma Esyn_compress (x : Fin N) (w : Hil (PartialPerm N)) : Esyn (compressU x w) = Esyn w := by
  rw [compressU_apply, map_sub, map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_zero, sub_zero]
  intro h hh
  rw [Esyn_plus x h (Finset.mem_filter.mp hh).2, smul_zero]

/-! ### The assertion operators on completions and kets -/

lemma assertP_completion (x y : Fin N) (f : PartialPerm N) :
    assertP x y (completion f) =
      (if f x = some y then completion f else 0) +
      (if f x = none ∧ f.symm y = none then
        ((Real.sqrt ((freeIm f).card : ℝ) : ℂ))⁻¹ • completion (addPair f x y) else 0) := by
  by_cases h1 : f x = some y
  · have h2 : ¬ (f x = none ∧ f.symm y = none) := fun h => by rw [h.1] at h1; simp at h1
    rw [if_pos h1, if_neg h2, add_zero, completion_eq, map_smul, assertP_Ssum, Tfilter_self f x y h1]
    rfl
  · rw [if_neg h1, zero_add]
    by_cases h2 : f x = none ∧ f.symm y = none
    · rw [if_pos h2, completion_eq, map_smul, assertP_Ssum, Tfilter_addPair f x y h2.1 h2.2,
        completion_eq, smul_smul]
      congr 1
      rw [size_addPair f x y h2.1 h2.2, card_freeIm]
      have hs := size_lt_of_notInDom f x h2.1
      obtain ⟨k, hk⟩ : ∃ k, N - size f = k + 1 := ⟨N - size f - 1, by omega⟩
      have hk' : N - (size f + 1) = k := by omega
      rw [hk, hk', Nat.factorial_succ]
      push_cast
      have h1' : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h2' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [Real.sqrt_mul h2'.le]
      have h3 : ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr h2').ne'
      have h4 : ((Real.sqrt ((k.factorial : ℝ)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr h1').ne'
      push_cast
      field_simp
    · rw [if_neg h2, completion_eq, map_smul, assertP_Ssum, Tfilter_empty f x y h1 h2,
        Finset.sum_empty, smul_zero]

lemma assertL_ket (x y : Fin N) (g : PartialPerm N) :
    assertL x y (ket g) = if g x = some y then ket g else 0 := by
  rw [assertL, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply, ite_smul, one_smul, zero_smul]
  simp [Finset.sum_ite_eq', Finset.mem_filter]

lemma Esyn_assertL (x y : Fin N) (w : Hil (PartialPerm N)) :
    Esyn (assertL x y w) = ∑ f, if f x = some y then w f • completion f else 0 := by
  rw [assertL, ContinuousLinearMap.sum_apply, map_sum]
  simp only [ketBra_apply, inner_ket_left, map_smul, Esyn_ket]
  rw [Finset.sum_filter]

lemma Esyn_assertL_v (x y : Fin N) (h : PartialPerm N) (hx : NotInDom h x) :
    Esyn (assertL x y (ket h - plusState x h)) =
      -(if h.symm y = none then
        ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ • completion (addPair h x y) else 0) := by
  have hx' : h x = none := hx
  rw [map_sub, assertL_ket, if_neg (by rw [hx']; simp), plusState, map_smul, map_sum]
  have e : ∀ b ∈ freeIm h, assertL x y (ket (addPair h x b)) =
      if b = y then ket (addPair h x b) else 0 := by
    intro b hb
    rw [assertL_ket, addPair_apply_self h x b hx' (Finset.mem_filter.mp hb).2]
    simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  by_cases hy : h.symm y = none
  · have hy' : y ∈ freeIm h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    rw [if_pos hy', if_pos hy, zero_sub, map_neg, map_smul, Esyn_ket]
  · have hy' : y ∉ freeIm h := fun hm => hy (Finset.mem_filter.mp hm).2
    rw [if_neg hy', if_neg hy]
    simp

lemma inner_v (x : Fin N) (h : PartialPerm N) (w : Hil (PartialPerm N)) :
    inner ℂ (ket h - plusState x h) w =
      w h - ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ * ∑ b ∈ freeIm h, w (addPair h x b) := by
  rw [inner_sub_left, inner_ket_left, plusState, inner_smul_left, sum_inner]
  simp only [inner_ket_left]
  congr 2
  rw [map_inv₀, Complex.conj_ofReal]

/-! ### The frame range `K_r` -/

lemma Kr_apply (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    ∃ ψ, ∀ g, a g = inner ℂ (Gam N r (ket g)) ψ := by
  obtain ⟨ψ, rfl⟩ := ha
  refine ⟨ψ, fun g => ?_⟩
  rw [← inner_ket_left, ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right]

lemma synth_ket (r : ℕ) (g : PartialPerm N) :
    synth N r (ket g) = if size g = r then completion g else 0 := by
  rw [synth, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp [levelSet]

lemma Kr_support (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) (g : PartialPerm N)
    (hg : size g ≠ r) : a g = 0 := by
  obtain ⟨ψ, hψ⟩ := Kr_apply r a ha
  rw [hψ, Gam, ContinuousLinearMap.comp_apply, synth_ket, if_neg hg, map_zero, inner_zero_left]

lemma ProjLevel_completion (s : ℕ) (h : PartialPerm N) (hs : size h = s) :
    ProjLevel N (s + 1) (completion h) = 0 := by
  rw [ProjLevel, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro u hu
  have hu2 : u ∈ (Hle N s)ᗮ := (Submodule.mem_inf.mp hu).2
  have hc : completion h ∈ Hle N s := Submodule.subset_span ⟨h, hs.le, rfl⟩
  exact Submodule.inner_left_of_mem_orthogonal hc hu2

lemma Kr_zero_sum (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) (x : Fin N)
    (h : PartialPerm N) (hx : NotInDom h x) : ∑ b ∈ freeIm h, a (addPair h x b) = 0 := by
  obtain ⟨ψ, hψ⟩ := Kr_apply r a ha
  simp only [hψ]
  rw [← sum_inner, ← map_sum]
  have hsz : ∀ b ∈ freeIm h, size (addPair h x b) = size h + 1 := fun b hb =>
    size_addPair h x b hx (Finset.mem_filter.mp hb).2
  by_cases hr : size h + 1 = r
  · subst hr
    rw [Gam, ContinuousLinearMap.comp_apply, map_sum]
    have e : ∑ b ∈ freeIm h, synth N (size h + 1) (ket (addPair h x b)) =
        ∑ b ∈ freeIm h, completion (addPair h x b) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [synth_ket, if_pos (hsz b hb)]
    rw [e, completion_partition h x hx, map_smul, ProjLevel_completion (size h) h rfl, smul_zero,
      inner_zero_left]
  · rw [map_sum, Finset.sum_eq_zero, inner_zero_left]
    intro b hb
    rw [Gam, ContinuousLinearMap.comp_apply, synth_ket, if_neg (by rw [hsz b hb]; exact hr),
      map_zero]

lemma assertP_inner (x y : Fin N) (v w : Hil (Equiv.Perm (Fin N))) :
    inner ℂ (assertP x y v) w = inner ℂ v (assertP x y w) := by
  rw [assertP, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro φ _
  rw [ketBra_apply, ketBra_apply, inner_smul_left, inner_smul_right, inner_ket_left, inner_ket_left,
    ← inner_conj_symm v (ket φ), inner_ket_left]
  ring

/-! ### Orthogonal decomposition -/

lemma Hle_mono {r s : ℕ} (h : r ≤ s) : Hle N r ≤ Hle N s := by
  apply Submodule.span_mono
  rintro v ⟨f, hf, rfl⟩
  exact ⟨f, hf.trans h, rfl⟩

/-! ### Coefficients of the compression -/

lemma compress_coeff (x : Fin N) (w : Hil (PartialPerm N)) (g : PartialPerm N) :
    compressU x w g = w g - ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (ket h - plusState x h) w * (ket h - plusState x h) g := by
  rw [compressU_apply, PiLp.sub_apply, sum_apply']
  simp only [PiLp.smul_apply, smul_eq_mul]

lemma v_coeff (x : Fin N) (h g : PartialPerm N) :
    (ket h - plusState x h) g = (if g = h then 1 else 0) -
      ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ *
        ∑ b ∈ freeIm h, (if g = addPair h x b then 1 else 0) := by
  rw [PiLp.sub_apply, ket_apply, plusState, PiLp.smul_apply, sum_apply', smul_eq_mul]
  simp only [ket_apply]

lemma assertL_coeff (x y : Fin N) (w : Hil (PartialPerm N)) (f : PartialPerm N) :
    assertL x y w f = if f x = some y then w f else 0 := by
  rw [assertL, ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_filter]

/-- `C_x a` agrees with `a` off the compression vectors of level-`r` points, for `a ∈ K_r`. -/
lemma compress_Kr_coeff (r : ℕ) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (f : PartialPerm N) :
    compressU x a f = a f - ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      a h * (ket h - plusState x h) f := by
  rw [compress_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  rw [inner_v, Kr_zero_sum r a ha x h (Finset.mem_filter.mp hh).2, mul_zero, sub_zero]

lemma v_coeff_eq_zero (x : Fin N) (h g : PartialPerm N) (hgh : g ≠ h)
    (hsz : size h + 1 ≠ size g ∨ ¬ NotInDom h x) :
    (ket h - plusState x h) g = 0 := by
  rw [v_coeff, if_neg hgh, zero_sub, neg_eq_zero, mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro b hb
  rw [if_neg]
  intro hg
  rcases hsz with hs | hd
  · apply hs
    rw [hg, size_addPair h x b ?_ (Finset.mem_filter.mp hb).2]
    by_contra hx
    -- if `x ∈ dom h`, `addPair` is the identity
    have : addPair h x b = h := by simp [addPair, hx]
    rw [this] at hg
    exact hgh hg
  · -- `x ∈ dom h`: then `addPair h x b = h`
    have : addPair h x b = h := by
      have hx : ¬ h x = none := hd
      simp [addPair, hx]
    rw [this] at hg
    exact hgh hg

/-- `C_x a` is supported on levels `r` and `r + 1` for `a ∈ K_r`. -/
lemma compress_Kr_support (r : ℕ) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (f : PartialPerm N) (hf : size f ≠ r ∧ size f ≠ r + 1) : compressU x a f = 0 := by
  rw [compress_Kr_coeff r x a ha, Kr_support r a ha f hf.1, zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro h hh
  by_cases hhr : size h = r
  · rw [v_coeff_eq_zero x h f (fun e => hf.1 (e ▸ hhr)) (Or.inl (by omega)), mul_zero]
  · rw [Kr_support r a ha h hhr, zero_mul]

/-- On level-`r` points with `x` in the domain, `C_x a = a`. -/
lemma compress_Kr_in (r : ℕ) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (f : PartialPerm N) (hf : size f = r) (hx : ¬ NotInDom f x) : compressU x a f = a f := by
  rw [compress_Kr_coeff r x a ha, sub_eq_self]
  apply Finset.sum_eq_zero
  intro h hh
  have hhx := (Finset.mem_filter.mp hh).2
  by_cases hhr : size h = r
  · rw [v_coeff_eq_zero x h f (fun e => hx (e ▸ hhx)) (Or.inl (by omega)), mul_zero]
  · rw [Kr_support r a ha h hhr, zero_mul]

lemma v_coeff_eq_zero' (x : Fin N) (h g : PartialPerm N) (hgh : g ≠ h) (hg : NotInDom g x) :
    (ket h - plusState x h) g = 0 := by
  rw [v_coeff, if_neg hgh, zero_sub, neg_eq_zero, mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro b hb
  rw [if_neg]
  intro hgb
  by_cases hx : h x = none
  · have := addPair_apply_self h x b hx (Finset.mem_filter.mp hb).2
    rw [← hgb] at this
    have hg' : g x = none := hg
    rw [hg'] at this
    exact absurd this (by simp)
  · have : addPair h x b = h := by simp [addPair, hx]
    rw [this] at hgb
    exact hgh hgb

lemma v_coeff_self (x : Fin N) (g : PartialPerm N) (hg : NotInDom g x) :
    (ket g - plusState x g) g = 1 := by
  rw [v_coeff, if_pos rfl, sub_eq_self, mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro b hb
  rw [if_neg]
  intro hgb
  have hg' : g x = none := hg
  have := addPair_apply_self g x b hg' (Finset.mem_filter.mp hb).2
  rw [← hgb, hg'] at this
  exact absurd this (by simp)

/-- The level-`(r-1)` coefficients of `M_{x,y} a` for `a ∈ K_r`. -/
lemma compM_Kr_low (r : ℕ) (hr : 1 ≤ r) (x y : Fin N) (a : Hil (PartialPerm N))
    (ha : a ∈ Kr N r) (g : PartialPerm N) (hg : size g = r - 1) :
    compM x y a g = if g x = none ∧ g.symm y = none then
      ((Real.sqrt ((freeIm g).card : ℝ) : ℂ))⁻¹ * a (addPair g x y) else 0 := by
  rw [compM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, compressU_adjoint]
  set u := assertL x y (compressU x a) with hu
  have hu1 : ∀ f, size f ≠ r ∧ size f ≠ r + 1 → u f = 0 := by
    intro f hf
    rw [hu, assertL_coeff, compress_Kr_support r x a ha f hf]
    simp
  have hu2 : ∀ f, size f = r → ¬ NotInDom f x → u f = if f x = some y then a f else 0 := by
    intro f hf hx
    rw [hu, assertL_coeff, compress_Kr_in r x a ha f hf hx]
  rw [compress_coeff, hu1 g (by omega), zero_sub]
  by_cases hgx : NotInDom g x
  · have hgx' : g x = none := hgx
    rw [Finset.sum_eq_single g]
    · rw [v_coeff_self x g hgx, mul_one, inner_v, hu1 g (by omega), zero_sub]
      have e : ∀ b ∈ freeIm g, u (addPair g x b) = if b = y then a (addPair g x b) else 0 := by
        intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        rw [hu2 (addPair g x b) (by rw [size_addPair g x b hgx' hb']; omega)
          (by unfold NotInDom; rw [addPair_apply_self g x b hgx' hb']; simp),
          addPair_apply_self g x b hgx' hb']
        simp
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
      by_cases hy : g.symm y = none
      · have hy' : y ∈ freeIm g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        rw [if_pos hy', if_pos ⟨hgx', hy⟩]
        ring
      · have hy' : y ∉ freeIm g := fun hm => hy (Finset.mem_filter.mp hm).2
        rw [if_neg hy', if_neg (fun h => hy h.2)]
        ring
    · intro h _ hhg
      rw [v_coeff_eq_zero' x h g (Ne.symm hhg) hgx, mul_zero]
    · intro hg'
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgx⟩ :
        g ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x)) hg'
  · rw [if_neg (fun h => hgx h.1), neg_eq_zero]
    apply Finset.sum_eq_zero
    intro h hh
    have hhx := (Finset.mem_filter.mp hh).2
    have hgh : g ≠ h := fun e => hgx (e ▸ hhx)
    by_cases hs : size h + 1 = size g
    · have hi : inner ℂ (ket h - plusState x h) u = 0 := by
        rw [inner_v, hu1 h (by omega), Finset.sum_eq_zero, mul_zero, sub_zero]
        intro b hb
        have hhx' : h x = none := hhx
        exact hu1 _ (by rw [size_addPair h x b hhx' (Finset.mem_filter.mp hb).2]; omega)
      rw [hi, zero_mul]
    · rw [v_coeff_eq_zero x h g hgh (Or.inl hs), mul_zero]

lemma Hlevel_le_Hle (t : ℕ) : Hlevel N t ≤ Hle N t := by
  cases t with
  | zero => exact le_refl _
  | succ s => exact inf_le_left

lemma Lproj_coeff (j : ℕ) (v : Hil (PartialPerm N)) (g : PartialPerm N) :
    Lproj N j v g = if size g = j then v g else 0 := by
  rw [Lproj, ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [levelSet, Finset.mem_filter]

end L412Aux

open L412Aux in
/-- Lemma 4.12 (Carolan, Majenz, arXiv:2609.28469 (version of 2026-11-03, sha256 52ebc507…), p.20), in the convention of §4.4: `b⁻_y = L_{r−1} M_y a` for
`a ∈ K_r`, with no `V_r`. -/
theorem solution {N r : ℕ} (hr : 1 ≤ r) (h : 3 * r + 2 ≤ N) (x y : Fin N)
    {a : Hil (PartialPerm N)} (ha : a ∈ Kr N r) :
    Lproj N (r - 1) (compM x y a) ∈ Kr N (r - 1) := by
  obtain ⟨ψ, hψ⟩ := Kr_apply r a ha
  set ψ' := ProjLevel N r ψ with hψ'
  have hψ'mem : ψ' ∈ Hlevel N r := Submodule.starProjection_apply_mem _ _
  have ha' : ∀ f, size f = r → a f = inner ℂ (completion f) ψ' := by
    intro f hf
    rw [hψ f, Gam, ContinuousLinearMap.comp_apply, synth_ket, if_pos hf, ProjLevel,
      Submodule.inner_starProjection_left_eq_right]
    rfl
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  -- the band decomposition of `Q ψ'`
  have hband := (CompPermOracle.lemma_4_5 (N := N)).1 x y (t + 1) ψ' hψ'mem
  obtain ⟨u12, hu12, u3, hu3, hsum⟩ := Submodule.mem_sup.mp hband
  obtain ⟨u1, hu1, u2, hu2, hsum12⟩ := Submodule.mem_sup.mp hu12
  have hu1' : u1 ∈ Hlevel N t := hu1
  have hu2' : u2 ∈ (Hle N t)ᗮ := (Submodule.mem_inf.mp hu2).2
  have hu3' : u3 ∈ (Hle N t)ᗮ :=
    Submodule.orthogonal_le (Hle_mono (by omega)) (Submodule.mem_inf.mp hu3).2
  have hψ'perp : ψ' ∈ (Hle N t)ᗮ := (Submodule.mem_inf.mp hψ'mem).2
  refine ⟨assertP x y ψ', ?_⟩
  ext g
  simp only [ContinuousLinearMap.coe_coe]
  rw [← inner_ket_left, ContinuousLinearMap.adjoint_inner_right, Gam,
    ContinuousLinearMap.comp_apply, synth_ket, Lproj_coeff]
  by_cases hg : size g = t
  · rw [if_pos hg, if_pos hg]
    have hT : completion g ∈ Hle N t := Submodule.subset_span ⟨g, hg.le, rfl⟩
    -- remove the projector
    have e1 : inner ℂ (ProjLevel N t (completion g)) (assertP x y ψ') =
        inner ℂ (completion g) (assertP x y ψ') := by
      have hP : ProjLevel N t (completion g) ∈ Hle N t :=
        Hlevel_le_Hle t (Submodule.starProjection_apply_mem _ _)
      rw [← hsum, ← hsum12, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        Submodule.inner_right_of_mem_orthogonal hP hu2',
        Submodule.inner_right_of_mem_orthogonal hP hu3',
        Submodule.inner_right_of_mem_orthogonal hT hu2',
        Submodule.inner_right_of_mem_orthogonal hT hu3', ProjLevel,
        Submodule.inner_starProjection_left_eq_right,
        (Submodule.starProjection_eq_self_iff).mpr hu1']
    rw [e1, ← assertP_inner, assertP_completion, inner_add_left,
      compM_Kr_low (t + 1) (by omega) x y a ha g (by omega)]
    have e2 : inner ℂ (if g x = some y then completion g else 0) ψ' = 0 := by
      split_ifs
      · exact Submodule.inner_right_of_mem_orthogonal hT hψ'perp
      · exact inner_zero_left _
    rw [e2, zero_add]
    split_ifs with hc
    · rw [inner_smul_left, ha' (addPair g x y) (by rw [size_addPair g x y hc.1 hc.2, hg]),
        map_inv₀, Complex.conj_ofReal]
    · exact inner_zero_left _
  · rw [if_neg hg, if_neg hg, map_zero, inner_zero_left]
