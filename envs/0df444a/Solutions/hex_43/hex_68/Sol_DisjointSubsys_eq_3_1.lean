-- Prove2me | solution 1 for DisjointSubsys.eq_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:55:10.840091+00:00
-- url     : https://prove2.me/submissions/0949452c-534c-44e5-8ecd-4c1ccd1473e6

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork

noncomputable section

open DisjointSubsys
open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace Eq31Aux

instance instSCMatrixGate (q : ℕ) :
    SecondCountableTopology (Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin q × Fin q → Fin q × Fin q → ℂ))

instance instSCGate (q : ℕ) : SecondCountableTopology (Gate q) :=
  TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val

/-- `(Re tr S)² ≤ D · Re tr(S S)` for Hermitian `S` (Cauchy–Schwarz). -/
lemma re_trace_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)
    (hS : S.IsHermitian) :
    (S.trace.re) ^ 2 ≤ (Fintype.card ι : ℝ) * (S * S).trace.re := by
  have h1 : S.trace.re = ∑ i, (S i i).re := by
    simp [Matrix.trace, Complex.re_sum]
  have h2 : (S * S).trace.re = ∑ i, ∑ j, Complex.normSq (S j i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hij : S i j = star (S j i) := (hS.apply i j).symm
    rw [hij, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [h1, h2]
  calc (∑ i, (S i i).re) ^ 2 ≤ (Finset.univ.card : ℝ) * ∑ i, (S i i).re ^ 2 := by
        exact_mod_cast sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (S i i).re)
    _ = (Fintype.card ι : ℝ) * ∑ i, (S i i).re ^ 2 := by rw [Finset.card_univ]
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, Complex.normSq (S j i) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc (S i i).re ^ 2 ≤ Complex.normSq (S i i) := by
              rw [Complex.normSq_apply]; nlinarith [sq_nonneg (S i i).im]
          _ ≤ ∑ j, Complex.normSq (S j i) :=
              Finset.single_le_sum (f := fun j => Complex.normSq (S j i))
                (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

/-- A unitary preserves unit vectors. -/
lemma isUnitVec_mulVec {q n : ℕ} (U : Matrix (Config q n) (Config q n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Config q n) ℂ) (φ : Config q n → ℂ) (hφ : IsUnitVec φ) :
    IsUnitVec (U *ᵥ φ) := by
  have hU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  unfold IsUnitVec at hφ ⊢
  have hc : ∀ w : Config q n → ℂ, ∑ x, ‖w x‖ ^ 2 = (∑ x, star (w x) * w x).re := by
    intro w
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [hc] at hφ ⊢
  rw [← hφ]
  congr 1
  have h1 : ∀ y y', ∑ x, star (U x y) * U x y' = if y = y' then 1 else 0 := by
    intro y y'
    have := congrFun (congrFun hU' y) y'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  calc ∑ x, star ((U *ᵥ φ) x) * (U *ᵥ φ) x
      = ∑ x, ∑ y, ∑ y', star (U x y * φ y) * (U x y' * φ y') := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [Matrix.mulVec, dotProduct]
        rw [star_sum, Finset.sum_mul_sum]
    _ = ∑ y, ∑ x, ∑ y', star (U x y * φ y) * (U x y' * φ y') := Finset.sum_comm
    _ = ∑ y, ∑ y', ∑ x, star (U x y * φ y) * (U x y' * φ y') := by
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ = ∑ y, ∑ y', star (φ y) * φ y' * ∑ x, star (U x y) * U x y' := by
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => ?_))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [star_mul']
        ring
    _ = ∑ y, star (φ y) * φ y := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        simp_rw [h1, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp

lemma merge_eq {q n : ℕ} (A : Finset (Fin n)) (x : A → Fin q)
    (z : {k : Fin n // k ∉ A} → Fin q) :
    merge A x z = (Equiv.piEquivPiSubtypeProd (fun k => k ∈ A) (fun _ => Fin q)).symm (x, z) :=
  rfl

lemma sum_config {q n : ℕ} (A : Finset (Fin n)) (F : Config q n → ℝ) :
    ∑ c, F c = ∑ x : A → Fin q, ∑ z : {k : Fin n // k ∉ A} → Fin q, F (merge A x z) := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun k => k ∈ A) (fun _ => Fin q)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

lemma reducedState_hermitian {q n : ℕ} (A : Finset (Fin n)) (ψ : Config q n → ℂ) :
    (reducedState A ψ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, reducedState, star_sum, star_mul', Complex.star_def,
    Complex.conj_conj]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

lemma reducedState_trace {q n : ℕ} (A : Finset (Fin n)) (ψ : Config q n → ℂ)
    (hψ : IsUnitVec ψ) : (reducedState A ψ).trace = 1 := by
  unfold IsUnitVec at hψ
  rw [sum_config A] at hψ
  simp only [Matrix.trace, Matrix.diag, reducedState]
  have : ∀ x z, ψ (merge A x z) * (starRingEnd ℂ) (ψ (merge A x z)) =
      ((‖ψ (merge A x z)‖ : ℂ) ^ 2) := by
    intro x z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp_rw [this]
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) hψ
  push_cast at h2
  exact h2

/-- Part 1 for a single unitary: `4 D(ρ, I/D)² ≤ D tr ρ² - 1`. -/
lemma part1 {q n : ℕ} (hq : 0 < q) (A : Finset (Fin n)) (U : Matrix (Config q n) (Config q n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Config q n) ℂ) (φ : Config q n → ℂ) (hφ : IsUnitVec φ) :
    4 * traceDistance (rhoA A U φ) (maxMixed (A → Fin q)) ^ 2 ≤
      (Fintype.card (A → Fin q) : ℝ) * purity (rhoA A U φ) - 1 := by
  set ρ := rhoA A U φ with hρdef
  haveI : Nonempty (A → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  set D : ℕ := Fintype.card (A → Fin q) with hDdef
  have hD : 0 < D := Fintype.card_pos
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hρh : ρ.IsHermitian := reducedState_hermitian A _
  have htr : ρ.trace = 1 := reducedState_trace A _ (isUnitVec_mulVec U hU φ hφ)
  set X : Matrix (A → Fin q) (A → Fin q) ℂ := ρ - maxMixed (A → Fin q) with hXdef
  have hmm : maxMixed (A → Fin q) = ((D : ℂ)⁻¹) • (1 : Matrix (A → Fin q) (A → Fin q) ℂ) := rfl
  have hXsa : IsSelfAdjoint X := by
    have hstar : star ((D : ℂ)⁻¹) = (D : ℂ)⁻¹ := by simp
    show Xᴴ = X
    rw [hXdef, conjTranspose_sub, hρh.eq, hmm, conjTranspose_smul, conjTranspose_one, hstar]
  have hXX : (X * X).trace.re = purity ρ - 1 / D := by
    rw [hXdef, hmm]
    have : (ρ - (D : ℂ)⁻¹ • (1 : Matrix (A → Fin q) (A → Fin q) ℂ)) *
        (ρ - (D : ℂ)⁻¹ • (1 : Matrix (A → Fin q) (A → Fin q) ℂ)) =
        ρ * ρ - (2 * (D : ℂ)⁻¹) • ρ + ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) • 1 := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      rw [two_mul, add_smul]
      abel
    rw [this, trace_add, trace_sub, trace_smul, trace_smul, trace_one, htr, ← hDdef]
    unfold purity
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul]
    have h1 : ((2 * (D : ℂ)⁻¹) * 1).re = 2 / D := by
      rw [show (2 * (D : ℂ)⁻¹) * 1 = ((2 / (D : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have h2 : (((D : ℂ)⁻¹ * (D : ℂ)⁻¹) * (D : ℂ)).re = 1 / D := by
      rw [show ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) * (D : ℂ) = ((1 / (D : ℝ) : ℝ) : ℂ) by
        push_cast; field_simp, Complex.ofReal_re]
    rw [h1, h2]
    ring
  have hTD : traceDistance ρ (maxMixed (A → Fin q)) = (CFC.abs X).trace.re / 2 := rfl
  have habsh : (CFC.abs X).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)).1
  have habs2 : CFC.abs X * CFC.abs X = X * X := by
    rw [CFC.abs_mul_abs]
    have : star X = X := hXsa
    rw [this]
  have hcs := re_trace_sq_le (CFC.abs X) habsh
  rw [habs2, hXX] at hcs
  rw [hTD]
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have : (D : ℝ) * (purity ρ - 1 / D) = D * purity ρ - 1 := by
    field_simp
  rw [this] at hcs
  nlinarith [hcs]


/-- The site map of a layer. -/
def siteMap (n : ℕ) (b : Bool) : Fin (n / 2) × Fin 2 → Fin n :=
  fun p => if p.2 = 0 then gateFst n b p.1 else gateSnd n b p.1

lemma gateSnd_false_val (n : ℕ) (hn : Even n) (j : Fin (n / 2)) :
    (gateSnd n false j).val = if 2 * j.val + 2 < n then 2 * j.val + 2 else 0 := by
  have hj := j.isLt
  have h2 : 2 * j.val + 2 ≤ n := by obtain ⟨m, hm⟩ := hn; omega
  simp only [gateSnd, Bool.false_eq_true, if_false]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : 2 * j.val + 2 = n := by omega
    rw [this, Nat.mod_self]

lemma siteMap_val (n : ℕ) (hn : Even n) (b : Bool) (j : Fin (n / 2)) (c : Fin 2) :
    (siteMap n b (j, c)).val = if b then 2 * j.val + c.val else
      (if c.val = 0 then 2 * j.val + 1 else (if 2 * j.val + 2 < n then 2 * j.val + 2 else 0)) := by
  fin_cases c <;> cases b <;> simp [siteMap, gateFst, gateSnd_false_val n hn] <;> simp [gateSnd]

lemma siteMap_injective (n : ℕ) (hn : Even n) (b : Bool) :
    Function.Injective (siteMap n b) := by
  rintro ⟨j, c⟩ ⟨j', c'⟩ h
  have hv := congrArg Fin.val h
  rw [siteMap_val n hn, siteMap_val n hn] at hv
  have hj := j.isLt
  have hj' := j'.isLt
  have hc := c.isLt
  have hc' := c'.isLt
  obtain ⟨m, hm⟩ := hn
  have key : j.val = j'.val ∧ c.val = c'.val := by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hv <;>
      (try split_ifs at hv) <;> omega
  exact Prod.ext (Fin.ext key.1) (Fin.ext key.2)

lemma card_pairs (n : ℕ) (hn : Even n) : Fintype.card (Fin (n / 2) × Fin 2) = n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.div_two_mul_two_of_even hn

/-- The coordinates of a configuration along the gate pairs of a layer. -/
lemma exists_pairEquiv {q : ℕ} (n : ℕ) (hn : Even n) (b : Bool) :
    ∃ Φ : Config q n ≃ (Fin (n / 2) → Fin q × Fin q),
      ∀ y j, Φ y j = (y (gateFst n b j), y (gateSnd n b j)) := by
  have hbij : Function.Bijective (siteMap n b) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨siteMap_injective n hn b, by rw [card_pairs n hn, Fintype.card_fin]⟩
  set e := Equiv.ofBijective _ hbij with he
  refine ⟨((Equiv.arrowCongr e.symm (Equiv.refl (Fin q))).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight (fun _ => finTwoArrowEquiv (Fin q))), ?_⟩
  intro y j
  simp [Equiv.arrowCongr, Equiv.curry, finTwoArrowEquiv, he, siteMap]

lemma layer_unitary {q : ℕ} (n : ℕ) (hn : Even n) (b : Bool) (gates : Fin (n / 2) → Gate q) :
    layerMatrix b gates ∈ Matrix.unitaryGroup (Config q n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  obtain ⟨Φ, hΦ⟩ := exists_pairEquiv (q := q) n hn b
  set G : Fin (n / 2) → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ := fun j => (gates j : _)
    with hG
  have hL : ∀ x y, layerMatrix b gates x y = ∏ j, G j (Φ x j) (Φ y j) := by
    intro x y
    simp only [layerMatrix, hΦ, hG]
  have hGu : ∀ j a c, ∑ p, G j a p * star (G j c p) = if a = c then 1 else 0 := by
    intro j a c
    have h1 := Matrix.mem_unitaryGroup_iff.mp (gates j).2
    have := congrFun (congrFun h1 a) c
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply, hG] using this
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc ∑ y, layerMatrix b gates x y * star (layerMatrix b gates) y z
      = ∑ y, ∏ j, (G j (Φ x j) (Φ y j) * star (G j (Φ z j) (Φ y j))) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Matrix.star_apply, hL, hL, star_prod, ← Finset.prod_mul_distrib]
    _ = ∑ Y : Fin (n / 2) → Fin q × Fin q, ∏ j, (G j (Φ x j) (Y j) * star (G j (Φ z j) (Y j))) :=
        Φ.sum_comp (fun Y => ∏ j, (G j (Φ x j) (Y j) * star (G j (Φ z j) (Y j))))
    _ = ∏ j, ∑ p, (G j (Φ x j) p * star (G j (Φ z j) p)) :=
        (Fintype.prod_sum (fun j p => G j (Φ x j) p * star (G j (Φ z j) p))).symm
    _ = ∏ j, (if Φ x j = Φ z j then (1 : ℂ) else 0) := by
        refine Finset.prod_congr rfl (fun j _ => hGu j _ _)
    _ = if x = z then 1 else 0 := by
        by_cases hxz : x = z
        · subst hxz; simp
        · rw [if_neg hxz]
          have : ∃ j, Φ x j ≠ Φ z j := by
            by_contra hc
            push Not at hc
            exact hxz (Φ.injective (funext hc))
          obtain ⟨j, hj⟩ := this
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma foldl_unitary {q n t : ℕ} (hn : Even n) (g : Fin t → Fin (n / 2) → Gate q) (l : List (Fin t))
    (M : Matrix (Config q n) (Config q n) ℂ) (hM : M ∈ Matrix.unitaryGroup (Config q n) ℂ) :
    l.foldl (fun U s => layerMatrix (decide (s.val % 2 = 0)) (g s) * U) M ∈
      Matrix.unitaryGroup (Config q n) ℂ := by
  induction l generalizing M with
  | nil => exact hM
  | cons a l ih =>
    exact ih _ (Submonoid.mul_mem _ (layer_unitary n hn _ (g a)) hM)

lemma brickwork_unitary {q n t : ℕ} (hn : Even n) (g : Fin t → Fin (n / 2) → Gate q) :
    brickwork g ∈ Matrix.unitaryGroup (Config q n) ℂ :=
  foldl_unitary hn g _ 1 (Submonoid.one_mem _)

lemma cont_layer {q n t : ℕ} (b : Bool) (s : Fin t) :
    Continuous (fun g : Fin t → Fin (n / 2) → Gate q => layerMatrix b (g s)) := by
  apply continuous_pi; intro x
  apply continuous_pi; intro y
  simp only [layerMatrix]
  apply continuous_finsetProd
  intro j _
  have hcoe : Continuous (fun g : Fin t → Fin (n / 2) → Gate q =>
      ((g s j : Gate q) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply s))
  exact (continuous_apply _).comp ((continuous_apply _).comp hcoe)

lemma cont_foldl {q n t : ℕ} (l : List (Fin t))
    (M : (Fin t → Fin (n / 2) → Gate q) → Matrix (Config q n) (Config q n) ℂ) (hM : Continuous M) :
    Continuous (fun g => l.foldl (fun U s => layerMatrix (decide (s.val % 2 = 0)) (g s) * U)
      (M g)) := by
  induction l generalizing M with
  | nil => exact hM
  | cons a l ih => exact ih _ ((cont_layer _ a).matrix_mul hM)

lemma cont_purity {q n t : ℕ} (A : Finset (Fin n)) (φ : Config q n → ℂ) :
    Continuous (fun g : Fin t → Fin (n / 2) → Gate q => purity (rhoA A (brickwork g) φ)) := by
  have hB : Continuous (fun g : Fin t → Fin (n / 2) → Gate q => brickwork g) :=
    cont_foldl _ (fun _ => 1) continuous_const
  have hv : Continuous (fun g : Fin t → Fin (n / 2) → Gate q => brickwork g *ᵥ φ) :=
    hB.matrix_mulVec continuous_const
  have hred : Continuous (fun ψ : Config q n → ℂ => reducedState A ψ) := by
    apply continuous_pi; intro x
    apply continuous_pi; intro y
    show Continuous (fun ψ : Config q n → ℂ =>
      ∑ z : ({k : Fin n // k ∉ A} → Fin q), ψ (merge A x z) * (starRingEnd ℂ) (ψ (merge A y z)))
    apply continuous_finsetSum
    intro z _
    exact (continuous_apply _).mul (Complex.continuous_conj.comp (continuous_apply _))
  have hρ : Continuous (fun g : Fin t → Fin (n / 2) → Gate q => rhoA A (brickwork g) φ) :=
    hred.comp hv
  unfold purity
  exact Complex.continuous_re.comp ((hρ.matrix_mul hρ).matrix_trace)

end Eq31Aux

open Eq31Aux in
/-- **Eq. (3.1)** (arXiv:2609.00126v1, p. 22). For `n` (even) qudits of local dimension `q ≥ 2`,
any subsystem `A` with `D_A = q^{|A|}`, any unit initial vector `φ`, any depth `t` and any
`δ > 0`:
1. (Hölder chain, for every unitary `U`) `D(ρ_A(U), I_A/D_A) ≥ δ` implies
   `D_A tr(ρ_A(U)²) − 1 ≥ 4δ²`;
2. (Markov) `Pr_{U_t ∼ ν_t}[D(ρ_A(U_t), I_A/D_A) ≥ δ] ≤ (D_A E_{U_t∼ν_t} tr(ρ_A(U_t)²) − 1)/(4δ²)`. -/
theorem solution (q n t : ℕ) (hq : 2 ≤ q) (hn : Even n) (A : Finset (Fin n))
    (φ : Config q n → ℂ) (hφ : IsUnitVec φ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ U ∈ Matrix.unitaryGroup (Config q n) ℂ,
      δ ≤ traceDistance (rhoA A U φ) (maxMixed (A → Fin q)) →
        4 * δ ^ 2 ≤ (Fintype.card (A → Fin q) : ℝ) * purity (rhoA A U φ) - 1) ∧
    (gateLaw q n t {g | δ ≤ traceDistance (rhoA A (brickwork g) φ) (maxMixed (A → Fin q))}).toReal ≤
      ((Fintype.card (A → Fin q) : ℝ) * (∫ g, purity (rhoA A (brickwork g) φ) ∂gateLaw q n t) - 1) /
        (4 * δ ^ 2) := by
  have hq0 : 0 < q := by omega
  have hpart1 : ∀ U ∈ Matrix.unitaryGroup (Config q n) ℂ,
      δ ≤ traceDistance (rhoA A U φ) (maxMixed (A → Fin q)) →
        4 * δ ^ 2 ≤ (Fintype.card (A → Fin q) : ℝ) * purity (rhoA A U φ) - 1 := by
    intro U hU hTD
    have h := part1 hq0 A U hU φ hφ
    have : δ ^ 2 ≤ traceDistance (rhoA A U φ) (maxMixed (A → Fin q)) ^ 2 :=
      pow_le_pow_left₀ hδ.le hTD 2
    linarith
  refine ⟨hpart1, ?_⟩
  haveI : IsProbabilityMeasure (gateLaw q n t) := by
    unfold gateLaw; infer_instance
  set D : ℝ := (Fintype.card (A → Fin q) : ℝ) with hD
  set p : (Fin t → Fin (n / 2) → Gate q) → ℝ := fun g => purity (rhoA A (brickwork g) φ) with hp
  set f : (Fin t → Fin (n / 2) → Gate q) → ℝ := fun g => D * p g - 1 with hf
  -- nonnegativity: `D tr ρ² ≥ (tr ρ)² = 1`
  have hf0 : ∀ g, 0 ≤ f g := by
    intro g
    have hρh := reducedState_hermitian A (brickwork g *ᵥ φ)
    have htr := reducedState_trace A _ (isUnitVec_mulVec _ (brickwork_unitary hn g) φ hφ)
    have := re_trace_sq_le _ hρh
    rw [htr] at this
    simp only [Complex.one_re, one_pow] at this
    show 0 ≤ D * purity (rhoA A (brickwork g) φ) - 1
    unfold purity rhoA
    linarith
  -- integrability (continuous on a compact space)
  have hpc : Continuous p := cont_purity A φ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hpc.continuousOn
  have hint_p : Integrable p (gateLaw q n t) :=
    Integrable.of_bound hpc.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun g => hC g (Set.mem_univ g)))
  have hint : Integrable f (gateLaw q n t) :=
    (hint_p.const_mul D).sub (integrable_const 1)
  -- Markov's inequality
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hint
    (4 * δ ^ 2)
  -- event inclusion
  have hsub : {g | δ ≤ traceDistance (rhoA A (brickwork g) φ) (maxMixed (A → Fin q))} ⊆
      {g | 4 * δ ^ 2 ≤ f g} := by
    intro g hg
    exact hpart1 _ (brickwork_unitary hn g) hg
  have hmono : (gateLaw q n t
      {g | δ ≤ traceDistance (rhoA A (brickwork g) φ) (maxMixed (A → Fin q))}).toReal ≤
      (gateLaw q n t {g | 4 * δ ^ 2 ≤ f g}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hintf : ∫ g, f g ∂gateLaw q n t = D * (∫ g, p g ∂gateLaw q n t) - 1 := by
    rw [integral_sub (hint_p.const_mul D) (integrable_const 1), integral_const_mul]
    simp
  have h4 : 0 < 4 * δ ^ 2 := by positivity
  rw [le_div_iff₀ h4]
  rw [measureReal_def] at hmarkov
  calc (gateLaw q n t
        {g | δ ≤ traceDistance (rhoA A (brickwork g) φ) (maxMixed (A → Fin q))}).toReal *
        (4 * δ ^ 2)
      ≤ (gateLaw q n t {g | 4 * δ ^ 2 ≤ f g}).toReal * (4 * δ ^ 2) :=
        mul_le_mul_of_nonneg_right hmono h4.le
    _ = 4 * δ ^ 2 * (gateLaw q n t {g | 4 * δ ^ 2 ≤ f g}).toReal := mul_comm _ _
    _ ≤ ∫ g, f g ∂gateLaw q n t := hmarkov
    _ = D * (∫ g, p g ∂gateLaw q n t) - 1 := hintf
