-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.image_membership_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:41:31.773427+00:00
-- url     : https://prove2.me/submissions/319e0304-16dc-4a15-a4b8-35343bc07ac3

import Mathlib
import Definitions.hex_85.hex_17.Def_GraphIsoTesting_FixedGraph_BinarySystems

namespace GraphIsoTesting.FixedGraph
namespace BINAux

open Finset

lemma card_comp_mul {G H : Type} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H]
    [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (Q : H → Prop)
    [DecidablePred Q] :
    (univ.filter fun x => Q (f x)).card * Fintype.card H =
      (univ.filter Q).card * Fintype.card G := by
  set c := (univ.filter fun g => f g = 0).card with hcdef
  have hc : ∀ w, (univ.filter fun g => f g = w).card = c := fun w =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf w) ⟨0, map_zero f⟩
  have h1 : (univ.filter fun x => Q (f x)).card = (univ.filter Q).card * c := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter Q)
      (by intro x hx; simpa using hx)]
    rw [sum_congr rfl (g := fun _ => c)]
    · simp
    intro w hw
    rw [← hc w, filter_filter]
    congr 1
    apply filter_congr
    intro x _
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]; simpa using hw
  have h2 : Fintype.card G = Fintype.card H * c := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp)]
    rw [sum_congr rfl (g := fun _ => c) (fun w _ => hc w)]
    simp
  rw [h1, h2]; ring

/-- Counting lemma: for a predicate depending only on coordinates in an independent row set. -/
lemma count_eq {m k : ℕ} (A : BinaryMatrix m k) (D : Finset (Fin m))
    (hD : LinearIndependent Bit (fun j : D => A j.val))
    (P : (Fin m → Bit) → Prop) [DecidablePred P]
    (hP : ∀ b b' : Fin m → Bit, (∀ j ∈ D, b j = b' j) → (P b ↔ P b')) :
    (univ.filter fun x => P (A.mulVec x)).card * 2 ^ m =
      (univ.filter P).card * 2 ^ k := by
  classical
  let B : Matrix D (Fin k) Bit := A.submatrix (fun j : D => j.val) id
  have hBrows : LinearIndependent Bit B.row := hD
  have hrank : B.rank = Fintype.card D := hBrows.rank_matrix
  have hsurjB : Function.Surjective B.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hrank
  let R : (Fin m → Bit) →ₗ[Bit] (D → Bit) := LinearMap.funLeft Bit Bit (fun j : D => j.val)
  have hsurjR : Function.Surjective R :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  let Q : (D → Bit) → Prop := fun w => ∃ b, R b = w ∧ P b
  have hBx : ∀ x, B.mulVecLin x = R (A.mulVec x) := by
    intro x; funext j; rfl
  have hQR : ∀ b, Q (R b) ↔ P b := by
    intro b
    constructor
    · rintro ⟨b', hb', hP'⟩
      refine (hP b' b ?_).1 hP'
      intro j hj
      have := congrFun hb' ⟨j, hj⟩
      simpa [R] using this
    · intro h; exact ⟨b, rfl, h⟩
  have e1 := card_comp_mul B.mulVecLin.toAddMonoidHom hsurjB Q
  have e2 := card_comp_mul R.toAddMonoidHom hsurjR Q
  have e1' : (univ.filter fun x => P (A.mulVec x)).card * Fintype.card (D → Bit) =
      (univ.filter Q).card * Fintype.card (Fin k → Bit) := by
    convert e1 using 3
    ext x; simp only [mem_filter, mem_univ, true_and]; exact (hQR _).symm
  have e2' : (univ.filter P).card * Fintype.card (D → Bit) =
      (univ.filter Q).card * Fintype.card (Fin m → Bit) := by
    convert e2 using 3
    ext x; simp only [mem_filter, mem_univ, true_and]; exact (hQR _).symm
  clear e1 e2
  have e1 := e1'
  have e2 := e2'
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at e1 e2
  have hpos : 0 < 2 ^ Fintype.card D := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (univ.filter fun x => P (A.mulVec x)).card * 2 ^ m * 2 ^ Fintype.card D
      = ((univ.filter fun x => P (A.mulVec x)).card * 2 ^ Fintype.card D) * 2 ^ m := by ring
    _ = (univ.filter Q).card * 2 ^ k * 2 ^ m := by rw [e1]
    _ = ((univ.filter Q).card * 2 ^ m) * 2 ^ k := by ring
    _ = ((univ.filter P).card * 2 ^ Fintype.card D) * 2 ^ k := by rw [e2]
    _ = (univ.filter P).card * 2 ^ k * 2 ^ Fintype.card D := by ring

/-- `τ` is a root-to-leaf transcript of the tree. -/
def PathOK {Q R : Type} : (q : ℕ) → QueryTree Q R q → List (Q × R) → Prop
  | 0, _, τ => τ = []
  | _ + 1, .inl _, τ => τ = []
  | q + 1, .inr (qry, next), τ =>
      match τ with
      | [] => False
      | (qq, a) :: τ' => qq = qry ∧ PathOK q (next a) τ'

lemma exec_fst_iff {Q R : Type} (q : ℕ) (t : QueryTree Q R q) (b : Q → R)
    (τ : List (Q × R)) :
    (execute q t b).1 = τ ↔ PathOK q t τ ∧ ∀ p ∈ τ, b p.1 = p.2 := by
  induction q generalizing τ with
  | zero =>
    simp only [execute, PathOK]
    constructor
    · intro h; subst h; simp
    · intro h; exact h.1.symm
  | succ q ih =>
    rcases t with out | ⟨qry, next⟩
    · simp only [execute, PathOK]
      constructor
      · intro h; subst h; simp
      · intro h; exact h.1.symm
    · rcases τ with _ | ⟨⟨qq, a⟩, τ'⟩
      · simp [execute, PathOK]
      · simp only [execute, PathOK, List.cons.injEq, Prod.mk.injEq, List.mem_cons,
          forall_eq_or_imp]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have := (ih (next (b qry)) τ').1 h3
          exact ⟨⟨h1.symm, h2 ▸ this.1⟩, h1 ▸ h2, this.2⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          have e : b qry = a := h1 ▸ h3
          refine ⟨⟨h1.symm, e⟩, ?_⟩
          rw [e]; exact (ih (next a) τ').2 ⟨h2, h4⟩

lemma pathOK_length {Q R : Type} (q : ℕ) (t : QueryTree Q R q) (τ : List (Q × R))
    (h : PathOK q t τ) : τ.length ≤ q := by
  induction q generalizing τ with
  | zero => simp only [PathOK] at h; subst h; simp
  | succ q ih =>
    rcases t with out | ⟨qry, next⟩
    · simp only [PathOK] at h; subst h; simp
    · rcases τ with _ | ⟨⟨qq, a⟩, τ'⟩
      · simp
      · simp only [PathOK] at h
        have := ih (next a) τ' h.2
        simp; omega

lemma tree_map_eq {m k q : ℕ} (A : BinaryMatrix m k)
    (hrows : IndependentRowsUpTo A (q : ℝ)) (t : QueryTree (Fin m) Bit q) :
    (PMF.uniformOfFintype (Fin k → Bit)).map (fun x => (execute q t (A.mulVec x)).1) =
      (PMF.uniformOfFintype (Fin m → Bit)).map (fun b => (execute q t b).1) := by
  classical
  ext τ
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [Finset.sum_ite, Finset.sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  -- cardinal identity
  have key : (univ.filter fun x : Fin k → Bit => τ = (execute q t (A.mulVec x)).1).card * 2 ^ m =
      (univ.filter fun b : Fin m → Bit => τ = (execute q t b).1).card * 2 ^ k := by
    by_cases hp : PathOK q t τ
    · let D : Finset (Fin m) := (τ.map Prod.fst).toFinset
      have hD : LinearIndependent Bit (fun j : D => A j.val) := by
        apply hrows
        have h1 : D.card ≤ τ.length := by
          calc D.card ≤ (τ.map Prod.fst).length := List.toFinset_card_le _
            _ = τ.length := by simp
        have := pathOK_length q t τ hp
        exact_mod_cast h1.trans this
      have h := count_eq A D hD (fun b => ∀ p ∈ τ, b p.1 = p.2) (by
        intro b b' hbb'
        constructor
        · intro h p hp'
          rw [← hbb' p.1 (by simp [D]; exact ⟨p.2, hp'⟩)]; exact h p hp'
        · intro h p hp'
          rw [hbb' p.1 (by simp [D]; exact ⟨p.2, hp'⟩)]; exact h p hp')
      convert h using 3
      · apply filter_congr; intro x _
        rw [eq_comm, exec_fst_iff]; simp [hp]
      · apply filter_congr; intro x _
        rw [eq_comm, exec_fst_iff]; simp [hp]
    · have e1 : (univ.filter fun x : Fin k → Bit => τ = (execute q t (A.mulVec x)).1) = ∅ := by
        apply filter_false_of_mem; intro x _ h
        exact hp ((exec_fst_iff q t _ τ).1 h.symm).1
      have e2 : (univ.filter fun b : Fin m → Bit => τ = (execute q t b).1) = ∅ := by
        apply filter_false_of_mem; intro x _ h
        exact hp ((exec_fst_iff q t _ τ).1 h.symm).1
      rw [e1, e2]; simp
  set X := (univ.filter fun x : Fin k → Bit => τ = (execute q t (A.mulVec x)).1).card
  set Y := (univ.filter fun b : Fin m → Bit => τ = (execute q t b).1).card
  have key' : (X : ENNReal) * 2 ^ m = (Y : ENNReal) * 2 ^ k := by exact_mod_cast key
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  rw [ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]
  rw [mul_comm, key', mul_comm]


/-- The output of a run is determined by the tree and the transcript. -/
def OutOf {Q R : Type} : (q : ℕ) → QueryTree Q R q → List (Q × R) → Bool
  | 0, t, _ => t
  | _ + 1, .inl o, _ => o
  | q + 1, .inr (_, next), τ =>
      match τ with
      | [] => false
      | (_, a) :: τ' => OutOf q (next a) τ'

lemma exec_snd {Q R : Type} (q : ℕ) (t : QueryTree Q R q) (b : Q → R) :
    (execute q t b).2 = OutOf q t (execute q t b).1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rcases t with out | ⟨qry, next⟩
    · rfl
    · simp only [execute, OutOf]
      exact ih (next (b qry))

lemma tree_out_eq {m k q : ℕ} (A : BinaryMatrix m k)
    (hrows : IndependentRowsUpTo A (q : ℝ)) (t : QueryTree (Fin m) Bit q) :
    (PMF.uniformOfFintype (Fin k → Bit)).map (fun x => (execute q t (A.mulVec x)).2) =
      (PMF.uniformOfFintype (Fin m → Bit)).map (fun b => (execute q t b).2) := by
  have h1 : (fun x : Fin k → Bit => (execute q t (A.mulVec x)).2) =
      OutOf q t ∘ (fun x => (execute q t (A.mulVec x)).1) := funext fun x => exec_snd q t _
  have h2 : (fun b : Fin m → Bit => (execute q t b).2) =
      OutOf q t ∘ (fun b => (execute q t b).1) := funext fun b => exec_snd q t _
  rw [h1, h2, ← PMF.map_comp, ← PMF.map_comp, tree_map_eq A hrows t]

lemma avg_eq {m k q : ℕ} (A : BinaryMatrix m k)
    (hrows : IndependentRowsUpTo A (q : ℝ)) (T : RandomizedTester (Fin m) Bit q) :
    ∑ x : Fin k → Bit, ((2 : ENNReal) ^ k)⁻¹ * outputProbability T (A.mulVec x) true =
      ∑ b : Fin m → Bit, ((2 : ENNReal) ^ m)⁻¹ * outputProbability T b true := by
  have key : ((PMF.uniformOfFintype (Fin k → Bit)).bind fun x =>
        T.map fun tree => (execute q tree (A.mulVec x)).2) =
      ((PMF.uniformOfFintype (Fin m → Bit)).bind fun b =>
        T.map fun tree => (execute q tree b).2) := by
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin k → Bit)) T,
      PMF.bind_comm (PMF.uniformOfFintype (Fin m → Bit)) T]
    refine congrArg T.bind (funext fun tree => ?_)
    have := tree_out_eq A hrows tree
    simp only [← PMF.bind_pure_comp] at this
    exact this
  have := congrArg (fun p : PMF Bool => p true) key
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at this
  simpa [outputProbability] using this

lemma vol_bound (m : ℕ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ((univ.filter fun e : Fin m → Bit =>
        ((univ.filter fun j => e j ≠ 0).card : ℝ) ≤ β * m).card : ℝ) *
      Real.exp (β * m * Real.log β) ≤ (1 + β) ^ m := by
  classical
  have hprod : ∀ e : Fin m → Bit, β ^ (univ.filter fun j => e j ≠ 0).card =
      ∏ j, (if e j = 0 then (1 : ℝ) else β) := by
    intro e; rw [Finset.prod_ite]; simp
  have hsum : ∑ e : Fin m → Bit, β ^ (univ.filter fun j => e j ≠ 0).card = (1 + β) ^ m := by
    rw [Finset.sum_congr rfl (fun e _ => hprod e)]
    have h2 : (1 + β) = ∑ s : Bit, (if s = 0 then (1 : ℝ) else β) := by
      rw [show (∑ s : Bit, (if s = 0 then (1 : ℝ) else β)) =
          (if (0 : Bit) = 0 then (1 : ℝ) else β) + (if (1 : Bit) = 0 then (1 : ℝ) else β) from
          Fin.sum_univ_two _]
      simp
    rw [h2, Fintype.sum_pow]
  have hlogβ : Real.log β ≤ 0 := Real.log_nonpos hβ0.le hβ1
  rw [← hsum, ← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _e ∈ univ.filter (fun e : Fin m → Bit =>
          ((univ.filter fun j => e j ≠ 0).card : ℝ) ≤ β * m), Real.exp (β * m * Real.log β)
      ≤ ∑ e ∈ univ.filter (fun e : Fin m → Bit =>
          ((univ.filter fun j => e j ≠ 0).card : ℝ) ≤ β * m),
          β ^ (univ.filter fun j => e j ≠ 0).card := by
        apply Finset.sum_le_sum
        intro e he
        rw [mem_filter] at he
        rw [← Real.exp_log (pow_pos hβ0 _), Real.log_pow]
        apply Real.exp_le_exp.2
        exact mul_le_mul_of_nonpos_right he.2 hlogβ
    _ ≤ ∑ e : Fin m → Bit, β ^ (univ.filter fun j => e j ≠ 0).card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro e _ _; positivity

lemma arith_bound (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m k : ℕ) (hm : 4 ≤ ρ * m)
    (hk : (k : ℝ) ≤ (1 - ρ) * m) :
    4 * 2 ^ k * (1 + (ρ * Real.log 2 / 6) ^ 2) ^ m ≤
      2 ^ m * Real.exp ((ρ * Real.log 2 / 6) ^ 2 * m * Real.log ((ρ * Real.log 2 / 6) ^ 2)) := by
  set s := ρ * Real.log 2 / 6 with hs
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [hs]; nlinarith
  have e4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
    rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]; norm_num
  have e2k : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e2m : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e1b : (1 + s ^ 2) ^ m = Real.exp (m * Real.log (1 + s ^ 2)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [e4, e2k, e2m, e1b, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hlog1 : Real.log (1 + s ^ 2) ≤ s ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + s ^ 2 by positivity); linarith
  have hlogs : -(1 / s - 1) ≤ Real.log s := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / s by positivity)
    rw [one_div, Real.log_inv] at this
    rw [one_div]; linarith
  have hls2 : Real.log (s ^ 2) = 2 * Real.log s := by rw [Real.log_pow]; norm_num
  rw [hls2]
  have hss : s ^ 2 * (2 * Real.log s) ≥ -2 * s := by
    have : s ^ 2 * (1 / s - 1) = s - s ^ 2 := by field_simp
    nlinarith
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hsρ : 3 * s = ρ * Real.log 2 / 2 := by rw [hs]; ring
  have h1 : (k : ℝ) * Real.log 2 ≤ (1 - ρ) * m * Real.log 2 := by
    exact mul_le_mul_of_nonneg_right hk hl2.le
  have h2 : (m : ℝ) * Real.log (1 + s ^ 2) ≤ m * s := by
    have : s ^ 2 ≤ s := by nlinarith
    nlinarith
  have h3 : s ^ 2 * m * (2 * Real.log s) ≥ -2 * s * m := by nlinarith
  nlinarith

lemma notfar_card {m k : ℕ} (A : BinaryMatrix m k) (β : ℝ) :
    (univ.filter fun b : Fin m → Bit => (imageDistance A b : ℝ) ≤ β * m).card ≤
      2 ^ k * (univ.filter fun e : Fin m → Bit =>
        ((univ.filter fun j => e j ≠ 0).card : ℝ) ≤ β * m).card := by
  classical
  set W := univ.filter fun e : Fin m → Bit => ((univ.filter fun j => e j ≠ 0).card : ℝ) ≤ β * m
  have hsub : (univ.filter fun b : Fin m → Bit => (imageDistance A b : ℝ) ≤ β * m) ⊆
      ((univ : Finset (Fin k → Bit)) ×ˢ W).image (fun p => A.mulVec p.1 + p.2) := by
    intro b hb
    rw [mem_filter] at hb
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (Fin k → Bit)))
      Finset.univ_nonempty (fun x => hammingDistance (A.mulVec x) b)
    have hd : imageDistance A b = hammingDistance (A.mulVec x) b := by
      unfold imageDistance; convert hx
    rw [mem_image]
    refine ⟨(x, b - A.mulVec x), ?_, by simp⟩
    rw [mem_product, mem_filter]
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    have : (univ.filter fun j => (b - A.mulVec x) j ≠ 0) =
        univ.filter fun j => A.mulVec x j ≠ b j := by
      apply filter_congr; intro j _
      simp only [Pi.sub_apply, ne_eq, sub_eq_zero]; exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
    rw [this]
    have := hb.2
    rw [hd] at this
    unfold hammingDistance at this
    convert this
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := by rw [card_product]; simp [W]

end BINAux
end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph Finset in
theorem solution (ρ δ : ℝ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ β : ℝ, 0 < β ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ (k : ℕ) (A : BinaryMatrix m k), (k : ℝ) ≤ (1 - ρ) * (m : ℝ) →
        IndependentRowsUpTo A (δ * (m : ℝ)) →
        ∀ (q : ℕ) (T : RandomizedTester (Fin m) Bit q),
          IsImageTester A β T → δ * (m : ℝ) < (q : ℝ) := by
  classical
  set s := ρ * Real.log 2 / 6 with hs
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [hs]; nlinarith
  refine ⟨s ^ 2, by positivity, ⌈4 / ρ⌉₊, ?_⟩
  intro m hm k A hk hind q T hT
  by_contra hq
  have hq' : (q : ℝ) ≤ δ * m := not_lt.mp hq
  have hrows : IndependentRowsUpTo A (q : ℝ) := fun S hS => hind S (hS.trans hq')
  have hmρ : 4 ≤ ρ * m := by
    have h1 : 4 / ρ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [div_le_iff₀ hρ₀] at h1; linarith
  set β := s ^ 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ]; nlinarith
  -- counting not-far vectors
  set W := univ.filter fun e : Fin m → Bit =>
    ((univ.filter fun j => e j ≠ 0).card : ℝ) ≤ β * m
  set NF := univ.filter fun b : Fin m → Bit => (imageDistance A b : ℝ) ≤ β * m
  have hvol := BINAux.vol_bound m β hβ0 hβ1
  have harith := BINAux.arith_bound ρ hρ₀ hρ₁ m k hmρ hk
  have hNF : (NF.card : ℝ) ≤ 2 ^ k * W.card := by
    exact_mod_cast BINAux.notfar_card A β
  have hE : 0 < Real.exp (β * m * Real.log β) := Real.exp_pos _
  have hN4 : (NF.card : ℝ) * 4 ≤ 2 ^ m := by
    have h1 : 4 * 2 ^ k * (W.card : ℝ) * Real.exp (β * m * Real.log β) ≤
        2 ^ m * Real.exp (β * m * Real.log β) := by
      calc 4 * 2 ^ k * (W.card : ℝ) * Real.exp (β * m * Real.log β)
          = 4 * 2 ^ k * ((W.card : ℝ) * Real.exp (β * m * Real.log β)) := by ring
        _ ≤ 4 * 2 ^ k * (1 + β) ^ m := by gcongr
        _ ≤ _ := harith
    have h2 := le_of_mul_le_mul_right h1 hE
    nlinarith
  -- averaging
  have havg := BINAux.avg_eq A hrows T
  have hfin : ∀ (n : ℕ) (o : Fin m → Bit), ((2 : ENNReal) ^ n)⁻¹ * outputProbability T o true ≠ ⊤ := by
    intro n o
    apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simp))
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hreal := congrArg ENNReal.toReal havg
  rw [ENNReal.toReal_sum (fun x _ => hfin k _), ENNReal.toReal_sum (fun b _ => hfin m _)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] at hreal
  set pr : (Fin m → Bit) → ℝ := fun b => (outputProbability T b true).toReal with hpr
  have hsum1 : ∀ b, pr b + (outputProbability T b false).toReal = 1 := by
    intro b
    have h := PMF.tsum_coe (T.map fun tree => (execute q tree b).2)
    rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))] at h'
    simpa [pr, outputProbability] using h'
  have hle1 : ∀ b, pr b ≤ 1 := by
    intro b
    have := hsum1 b
    have : 0 ≤ (outputProbability T b false).toReal := ENNReal.toReal_nonneg
    linarith
  have hconv : ∀ (o : Fin m → Bit) (c : Bool), (2 / 3 : ENNReal) ≤ outputProbability T o c →
      (2 / 3 : ℝ) ≤ (outputProbability T o c).toReal := by
    intro o c h
    have := (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by simp))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))).2 h
    have e : (2 / 3 : ENNReal).toReal = 2 / 3 := by
      rw [ENNReal.toReal_div]; norm_num
    rw [e] at this; exact this
  -- lower bound on image side
  have hL : (2 / 3 : ℝ) ≤ ∑ x : Fin k → Bit, ((2 : ℝ) ^ k)⁻¹ * pr (A.mulVec x) := by
    calc (2 / 3 : ℝ) = ∑ x : Fin k → Bit, ((2 : ℝ) ^ k)⁻¹ * (2 / 3) := by
          rw [Finset.sum_const, card_univ]; simp
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro x _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hconv _ true ((hT (A.mulVec x)).1 ⟨x, rfl⟩)
  -- upper bound on uniform side
  have hpt : ∀ b, pr b ≤ 1 / 3 + 2 / 3 * (if b ∈ NF then (1 : ℝ) else 0) := by
    intro b
    by_cases hb : b ∈ NF
    · simp only [hb, if_true]; linarith [hle1 b]
    · simp only [hb, if_false]
      have hfar : β * m < (imageDistance A b : ℝ) := by
        simp only [NF, mem_filter, mem_univ, true_and, not_le] at hb; exact hb
      have := hconv b false ((hT b).2 hfar)
      linarith [hsum1 b]
  have hU : ∑ b : Fin m → Bit, ((2 : ℝ) ^ m)⁻¹ * pr b ≤ 1 / 2 := by
    calc ∑ b : Fin m → Bit, ((2 : ℝ) ^ m)⁻¹ * pr b
        ≤ ∑ b : Fin m → Bit, ((2 : ℝ) ^ m)⁻¹ * (1 / 3 + 2 / 3 * (if b ∈ NF then (1 : ℝ) else 0)) := by
          apply Finset.sum_le_sum; intro b _
          exact mul_le_mul_of_nonneg_left (hpt b) (by positivity)
      _ = ((2 : ℝ) ^ m)⁻¹ * (2 ^ m / 3 + 2 / 3 * NF.card) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            card_univ, Finset.sum_ite_mem, univ_inter, Finset.sum_const]
          simp; ring
      _ ≤ 1 / 2 := by
          have h2m : (0 : ℝ) < 2 ^ m := by positivity
          rw [inv_mul_le_iff₀ h2m]; nlinarith
  have : (2 / 3 : ℝ) ≤ 1 / 2 := by
    calc (2 / 3 : ℝ) ≤ _ := hL
      _ = _ := hreal
      _ ≤ 1 / 2 := hU
  norm_num at this
