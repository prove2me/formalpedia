-- Prove2me | Definitions.hex_c9.hex_4d.Def_ZI581_AMPA
-- name    : ZI581_AMPA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:48:31.716465+00:00
-- url     : https://prove2.me/theorems/c94d9a5d-1172-4aee-bb94-f52a1752cd6d
-- title:
--   Zamir reduction library: AMPA
-- statement:
--   Library chunk proving the analysis of the amplified inverter (Lemma 2.5): Woodbury's identity, the Freivalds bound for the inverse test, and Chebyshev's inequality for the rank-$r$ random walk give success probability at least $1-\delta$ on a uniformly random invertible input.
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Definitions.hex_f1.hex_22.Def_ZamirInversion581_Mult_RankOneWalk
import Definitions.hex_75.hex_e7.Def_ZI581_HL
import Definitions.hex_d1.hex_0b.Def_ZI581_ANA1

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FAA
open ZamirInversion581.Mult ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem woodZ_eq {m r : ℕ} (X : Matrix (Fin m) (Fin m) F) (U : Matrix (Fin m) (Fin r) F)
    (Vt : Matrix (Fin r) (Fin m) F) (hX : IsUnit X) (hY : IsUnit (X + U * Vt)) :
    woodZ (X + U * Vt)⁻¹ U Vt = X⁻¹ := by
  set Y := X + U * Vt with hYdef
  set J := Y⁻¹ with hJdef
  have hYd : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).1 hY
  have hXd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).1 hX
  have hJY : J * Y = 1 := Matrix.nonsing_inv_mul Y hYd
  have hYJ : Y * J = 1 := Matrix.mul_nonsing_inv Y hYd
  have hXe : X = Y - U * Vt := by simp [hYdef]
  have hJX : J * X = 1 - J * U * Vt := by
    rw [hXe, Matrix.mul_sub, hJY, Matrix.mul_assoc]
  have hXJ : X * J = 1 - U * (Vt * J) := by
    rw [hXe, Matrix.sub_mul, hYJ, Matrix.mul_assoc]
  have hJd : IsUnit J.det := by
    have : J.det * Y.det = 1 := by rw [← Matrix.det_mul, hJY, Matrix.det_one]
    exact isUnit_iff_exists_inv.2 ⟨_, this⟩
  have hKd : IsUnit (1 - Vt * (J * U)).det := by
    rw [Matrix.det_one_sub_mul_comm, ← hJX, Matrix.det_mul]
    exact hJd.mul hXd
  set K := 1 - Vt * (J * U) with hKdef
  have hKK : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hKd
  symm
  apply Matrix.inv_eq_right_inv
  unfold woodZ
  have h1 : (1 - U * (Vt * J)) * U = U * K := by
    rw [hKdef, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  calc X * (J + J * U * K⁻¹ * (Vt * J)) = X * J + (X * J) * U * K⁻¹ * (Vt * J) := by
        simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = (1 - U * (Vt * J)) + (U * K) * K⁻¹ * (Vt * J) := by rw [hXJ, h1]
    _ = 1 := by rw [Matrix.mul_assoc U K, hKK, Matrix.mul_one]; abel
theorem freivId_eq_pure {m : ℕ} (B C : Matrix (Fin m) (Fin m) F) (h : B * C = 1) (k : ℕ) :
    freivId B C k = PMF.pure true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw : ∀ w : Fin m → F, B *ᵥ (C *ᵥ w) = w := by
      intro w; rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
    simp only [freivId, ih, PMF.pure_map, hw, decide_true, Bool.true_and]
    exact PMF.bind_const _ _
theorem card_ker_le {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (hM : M ≠ 0) :
    (Finset.univ.filter fun w : Fin m → F => M *ᵥ w = 0).card * Fintype.card F ≤
      Fintype.card F ^ m := by
  obtain ⟨i, hi⟩ : ∃ i, M i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hM (funext hc)
  obtain ⟨j, hj⟩ : ∃ j, M i j ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hi (funext hc)
  let φ : (Fin m → F) →ₗ[F] F :=
    { toFun := fun w => ∑ k, M i k * w k
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.mul_sum, mul_left_comm] }
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨Pi.single j (t / M i j), ?_⟩
    simp [φ, Pi.single_apply]
    field_simp
  have hsub : (Finset.univ.filter fun w : Fin m → F => M *ᵥ w = 0) ⊆
      (Finset.univ.filter fun w : Fin m → F => φ w = 0) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have := congr_fun hw i
    simpa [φ, Matrix.mulVec, dotProduct] using this
  have hfib : ∀ t : F, (Finset.univ.filter fun w : Fin m → F => φ w = t).card =
      (Finset.univ.filter fun w : Fin m → F => φ w = 0).card := by
    intro t
    obtain ⟨w0, hw0⟩ := hsurj t
    refine Finset.card_bij (fun w _ => w - w0) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [map_sub, hw, hw0, sub_self]
    · intro a _ b _ hab; simpa using hab
    · intro b hb
      refine ⟨b + w0, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [map_add, hb, hw0, zero_add]
  have htot : ∑ t : F, (Finset.univ.filter fun w : Fin m → F => φ w = t).card =
      Fintype.card (Fin m → F) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ)
      (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin] at htot
  calc (Finset.univ.filter fun w : Fin m → F => M *ᵥ w = 0).card * Fintype.card F
      ≤ (Finset.univ.filter fun w : Fin m → F => φ w = 0).card * Fintype.card F :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = Fintype.card F ^ m := by rw [mul_comm]; exact htot
theorem freivId_le {m : ℕ} (B C : Matrix (Fin m) (Fin m) F) (h : B * C ≠ 1) (k : ℕ) :
    freivId B C k true ≤ ((Fintype.card F : ENNReal)⁻¹) ^ k := by
  have hM : B * C - 1 ≠ 0 := sub_ne_zero.2 h
  set P : (Fin m → F) → Prop := fun w => B *ᵥ (C *ᵥ w) = w with hP
  have hPiff : ∀ w, P w ↔ (B * C - 1) *ᵥ w = 0 := by
    intro w
    rw [hP]
    simp only
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero]
  have hcard : ((Finset.univ.filter P).card : ENNReal) / (Fintype.card (Fin m → F) : ENNReal) ≤
      (Fintype.card F : ENNReal)⁻¹ := by
    have hq0 : (Fintype.card F : ENNReal) ≠ 0 := by
      have : 0 < Fintype.card F := Fintype.card_pos
      exact_mod_cast this.ne'
    apply ENNReal.div_le_of_le_mul
    have e : (Finset.univ.filter P) = (Finset.univ.filter fun w => (B * C - 1) *ᵥ w = 0) := by
      ext w; simp [hPiff w]
    rw [e, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hq0)
      (Or.inl (ENNReal.natCast_ne_top _))]
    have := card_ker_le (B * C - 1) hM
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast this
  induction k with
  | zero => simp [freivId]
  | succ k ih =>
    rw [freivId, PMF.bind_apply]
    have e1 : ∀ w : Fin m → F,
        ((freivId B C k).map fun b => decide (B *ᵥ (C *ᵥ w) = w) && b) true =
          if P w then freivId B C k true else 0 := by
      intro w
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      by_cases hw : P w
      · have hw' : B *ᵥ (C *ᵥ w) = w := hw
        rw [if_pos hw]
        simp only [hw', decide_true, Bool.true_and, Bool.and_false, if_true, Bool.true_eq_false,
          if_false, add_zero]
      · have hw' : ¬ B *ᵥ (C *ᵥ w) = w := hw
        rw [if_neg hw]
        simp only [hw', decide_false, Bool.false_and, Bool.true_eq_false, if_false, add_zero]
    simp_rw [e1]
    calc ∑' w, (PMF.uniformOfFintype (Fin m → F)) w * (if P w then freivId B C k true else 0)
        = ((Finset.univ.filter P).card : ENNReal) / (Fintype.card (Fin m → F) : ENNReal) *
            freivId B C k true := by
          rw [tsum_fintype]
          simp only [PMF.uniformOfFintype_apply, mul_ite, mul_zero]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            ENNReal.div_eq_inv_mul]
          ring
      _ ≤ (Fintype.card F : ENNReal)⁻¹ * ((Fintype.card F : ENNReal)⁻¹) ^ k := by
          gcongr
      _ = ((Fintype.card F : ENNReal)⁻¹) ^ (k + 1) := by rw [pow_succ, mul_comm]
theorem unifMean_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℝ) :
    unifMean (fun a => g (e a)) = unifMean g := by
  unfold unifMean
  rw [Fintype.card_congr e, Equiv.sum_comp e g]
theorem unifMean_prod {α β : Type*} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    unifMean g = unifMean (fun a => unifMean (fun b => g (a, b))) := by
  unfold unifMean
  rw [← Finset.univ_product_univ, Finset.sum_product, Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_div, div_div]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
theorem unifMean_comm {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    unifMean (fun a => unifMean (fun b => g a b)) = unifMean (fun b => unifMean (fun a => g a b)) := by
  unfold unifMean
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [div_div, div_div, mul_comm (Fintype.card α : ℝ)]
def sumR1 {m r : ℕ} (c : Fin r → (Fin m → F) × (Fin m → F)) : Matrix (Fin m) (Fin m) F :=
  ∑ k, vecMulVec (c k).1 (c k).2
theorem iterate_walk_eq {m : ℕ} (r : ℕ) (f : Matrix (Fin m) (Fin m) F → ℝ)
    (X : Matrix (Fin m) (Fin m) F) :
    (rankOneWalk (F := F) (n := m))^[r] f X =
      unifMean (fun c : Fin r → (Fin m → F) × (Fin m → F) => f (X + sumR1 c)) := by
  induction r generalizing f X with
  | zero =>
    simp [unifMean, sumR1]
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih]
    rw [← unifMean_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => (Fin m → F) × (Fin m → F))), unifMean_prod]
    unfold rankOneWalk
    rw [unifMean_comm]
    refine congrArg unifMean (funext fun p => congrArg unifMean (funext fun c => ?_))
    congr 1
    simp only [Fin.consEquiv_apply, sumR1, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    abel
def pairEquiv (m r : ℕ) :
    (Fin r → (Fin m → F) × (Fin m → F)) ≃ Matrix (Fin m) (Fin r) F × Matrix (Fin r) (Fin m) F where
  toFun c := (Matrix.of fun i k => (c k).1 i, Matrix.of fun k j => (c k).2 j)
  invFun p := fun k => (fun i => p.1 i k, p.2 k)
  left_inv _ := rfl
  right_inv _ := rfl
theorem pairEquiv_mul {m r : ℕ} (c : Fin r → (Fin m → F) × (Fin m → F)) :
    (pairEquiv m r c).1 * (pairEquiv m r c).2 = sumR1 c := by
  ext i j
  simp only [pairEquiv, sumR1, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  rfl
theorem iterate_walk_eq_pair {m : ℕ} (r : ℕ) (f : Matrix (Fin m) (Fin m) F → ℝ)
    (X : Matrix (Fin m) (Fin m) F) :
    (rankOneWalk (F := F) (n := m))^[r] f X =
      unifMean (fun p : Matrix (Fin m) (Fin r) F × Matrix (Fin r) (Fin m) F => f (X + p.1 * p.2)) := by
  rw [iterate_walk_eq, ← unifMean_equiv (pairEquiv m r)]
  simp_rw [pairEquiv_mul]
end ZamirInversion581.Mult.ZI.FAA
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FAA
open ZamirInversion581.Mult ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
open Classical in
noncomputable def fE (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) : ENNReal :=
  if IsUnit Y then I m Y Y⁻¹ else 0
noncomputable def fS (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) : ℝ :=
  (fE I m Y).toReal
theorem fE_ne_top (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) : fE I m Y ≠ ⊤ := by
  unfold fE; split_ifs
  · exact PMF.apply_ne_top _ _
  · exact ENNReal.zero_ne_top
theorem fS_bounds (I : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ fS I m Y ∧ fS I m Y ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold fS fE; split_ifs
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  · simp
theorem unifM_toReal (a b : ℕ) (M : Matrix (Fin a) (Fin b) F) :
    (unifM a b M).toReal = ((Fintype.card (Matrix (Fin a) (Fin b) F) : ℝ))⁻¹ := by
  simp [unifM, PMF.uniformOfFintype_apply]
theorem trial_ge (I : InversionOracle F) (m r d : ℕ) (X : Matrix (Fin m) (Fin m) F)
    (hX : IsUnit X) :
    ∑ U, ∑ Vt, unifM m r U * (unifM r m Vt * fE I m (X + U * Vt)) ≤
      ampTrial I m r d X (some X⁻¹) := by
  unfold ampTrial
  rw [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_le_sum fun U _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  rw [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_le_sum fun Vt _ => ?_
  refine mul_le_mul' le_rfl ?_
  unfold fE
  split_ifs with hY
  · rw [PMF.bind_apply]
    refine le_trans ?_ (ENNReal.le_tsum (X + U * Vt)⁻¹)
    have hXd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).1 hX
    rw [woodZ_eq X U Vt hX hY, freivId_eq_pure X X⁻¹ (Matrix.mul_nonsing_inv X hXd) d,
      PMF.pure_map]
    simp only [if_true, PMF.pure_apply, mul_one]
    exact le_rfl
  · positivity
theorem trial_ge_real (I : InversionOracle F) (m r d : ℕ) (X : Matrix (Fin m) (Fin m) F)
    (hX : IsUnit X) :
    (rankOneWalk (F := F) (n := m))^[r] (fS I m) X ≤ (ampTrial I m r d X (some X⁻¹)).toReal := by
  refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (trial_ge I m r d X hX))
  rw [iterate_walk_eq_pair, unifMean_prod]
  rw [ENNReal.toReal_sum (fun U _ => ENNReal.sum_ne_top.2 fun Vt _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (fE_ne_top _ _ _)))]
  unfold unifMean
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [ENNReal.toReal_sum (fun Vt _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (fE_ne_top _ _ _)))]
  simp only [ENNReal.toReal_mul, unifM_toReal, fS]
  rw [Finset.sum_div, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Vt _ => ?_
  rw [div_eq_mul_inv, mul_assoc, mul_comm, mul_assoc, mul_left_comm]
  rfl
def badE {m : ℕ} (W : Matrix (Fin m) (Fin m) F) : Set (Option (Matrix (Fin m) (Fin m) F)) :=
  {o | o ≠ none ∧ o ≠ some W}
theorem bind_le {α β : Type*} (p : PMF α) (f : α → PMF β) (s : Set β) (c : ENNReal)
    (h : ∀ a, (f a).toOuterMeasure s ≤ c) : (p.bind f).toOuterMeasure s ≤ c := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, p a * (f a).toOuterMeasure s ≤ ∑' a, p a * c :=
        ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem trial_bad_le (I : InversionOracle F) (m r d : ℕ) (X : Matrix (Fin m) (Fin m) F) :
    (ampTrial I m r d X).toOuterMeasure (badE X⁻¹) ≤ ((Fintype.card F : ENNReal)⁻¹) ^ d := by
  unfold ampTrial
  refine bind_le _ _ _ _ fun U => bind_le _ _ _ _ fun Vt => bind_le _ _ _ _ fun J => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hZ : woodZ J U Vt = X⁻¹
  · have : (fun ok : Bool => if ok then some (woodZ J U Vt) else none) ⁻¹' badE X⁻¹ = ∅ := by
      ext b; cases b <;> simp [badE, hZ]
    rw [this, MeasureTheory.measure_empty]
    positivity
  · have hsub : (fun ok : Bool => if ok then some (woodZ J U Vt) else none) ⁻¹' badE X⁻¹ ⊆
        {true} := by
      intro b hb
      cases b
      · simp [badE] at hb
      · rfl
    refine le_trans (MeasureTheory.measure_mono hsub) ?_
    rw [PMF.toOuterMeasure_apply_singleton]
    refine freivId_le _ _ (fun h => hZ ?_) d
    exact (Matrix.inv_eq_right_inv h).symm
theorem trial_sum (I : InversionOracle F) (m r d : ℕ) (X W : Matrix (Fin m) (Fin m) F) :
    ampTrial I m r d X none + ampTrial I m r d X (some W) +
      (ampTrial I m r d X).toOuterMeasure (badE W) = 1 := by
  set t := ampTrial I m r d X
  rw [PMF.toOuterMeasure_apply_fintype, ← PMF.tsum_coe t, tsum_fintype, Fintype.sum_option,
    Fintype.sum_option]
  have e1 : (badE W).indicator t none = 0 := by simp [badE]
  have e2 : ∀ Z, (badE W).indicator t (some Z) = if Z = W then 0 else t (some Z) := by
    intro Z
    by_cases h : Z = W
    · simp [badE, h]
    · simp [badE, h, Set.indicator_apply]
  have e3 : ∀ Z, t (some Z) = (if Z = W then t (some Z) else 0) + (if Z = W then 0 else t (some Z)) := by
    intro Z; split_ifs <;> simp
  simp_rw [e1, e2]
  conv_rhs => rw [Finset.sum_congr rfl fun Z _ => e3 Z]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring
theorem ampIter_some (I : InversionOracle F) (m r d : ℕ) (X : Matrix (Fin m) (Fin m) F) (k : ℕ)
    (Z : Matrix (Fin m) (Fin m) F) : ampIter I m r d X k (some Z) = PMF.pure (some Z) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ampIter, ih]
theorem ampIter_succ_none (I : InversionOracle F) (m r d : ℕ) (X : Matrix (Fin m) (Fin m) F)
    (k : ℕ) (W : Matrix (Fin m) (Fin m) F) :
    ampIter I m r d X (k + 1) none (some W) =
      ampTrial I m r d X none * ampIter I m r d X k none (some W) + ampTrial I m r d X (some W) := by
  simp only [ampIter, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_option]
  simp [ampIter_some, PMF.pure_apply, mul_ite]
theorem iter_real (n0 a b : ℝ) (S : ℕ → ℝ) (h0 : S 0 = 0) (hS : ∀ k, S (k + 1) = n0 * S k + a)
    (hsum : n0 + a + b = 1) (hn0 : 0 ≤ n0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ k : ℕ, 1 - k * b - (1 - a) ^ k ≤ S k := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hS k]
    have h1a : 0 ≤ 1 - a := by linarith
    have hp : 0 ≤ (1 - a) ^ k := pow_nonneg h1a k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : n0 = 1 - a - b := by linarith
    subst e
    have := mul_le_mul_of_nonneg_left ih hn0
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg ha hb) hk) hb, mul_nonneg hb hp]
theorem ampOut_ge (I : InversionOracle F) (m s r d : ℕ) (X W : Matrix (Fin m) (Fin m) F) :
    ampIter I m r d X s none (some W) ≤ ampOut I m s r d X W := by
  unfold ampOut
  rw [PMF.map_apply]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (some W))
  simp
theorem good_input (I : InversionOracle F) (m s r d : ℕ) (X : Matrix (Fin m) (Fin m) F)
    (hX : IsUnit X) (a0 : ℝ) (ha0 : a0 ≤ (rankOneWalk (F := F) (n := m))^[r] (fS I m) X) :
    1 - s * ((Fintype.card F : ℝ)⁻¹) ^ d - Real.exp (-(a0 * s)) ≤
      (ampOut I m s r d X X⁻¹).toReal := by
  set t := ampTrial I m r d X
  have hsum := trial_sum I m r d X X⁻¹
  have hbad := trial_bad_le I m r d X
  have hfin1 : t none ≠ ⊤ := PMF.apply_ne_top _ _
  have hfin2 : t (some X⁻¹) ≠ ⊤ := PMF.apply_ne_top _ _
  have hfin3 : t.toOuterMeasure (badE X⁻¹) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hbad
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by
      have : 0 < Fintype.card F := Fintype.card_pos
      exact_mod_cast this.ne'))
  have hsumR : (t none).toReal + (t (some X⁻¹)).toReal + (t.toOuterMeasure (badE X⁻¹)).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin1 hfin2, ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) hfin3,
      hsum, ENNReal.toReal_one]
  have hbR : (t.toOuterMeasure (badE X⁻¹)).toReal ≤ ((Fintype.card F : ℝ)⁻¹) ^ d := by
    have := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by
      have : 0 < Fintype.card F := Fintype.card_pos
      exact_mod_cast this.ne'))) hbad
    simpa [ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  have hit := iter_real (t none).toReal (t (some X⁻¹)).toReal (t.toOuterMeasure (badE X⁻¹)).toReal
    (fun k => (ampIter I m r d X k none (some X⁻¹)).toReal) (by simp [ampIter])
    (fun k => by
      rw [ampIter_succ_none, ENNReal.toReal_add (ENNReal.mul_ne_top hfin1 (PMF.apply_ne_top _ _)) hfin2,
        ENNReal.toReal_mul])
    hsumR ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg s
  have hout := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (ampOut_ge I m s r d X X⁻¹)
  have ha := trial_ge_real I m r d X hX
  set a := (t (some X⁻¹)).toReal
  set b := (t.toOuterMeasure (badE X⁻¹)).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have h1a : 0 ≤ 1 - a := by linarith [(ENNReal.toReal_nonneg : 0 ≤ (t none).toReal)]
  have hpow : (1 - a) ^ s ≤ Real.exp (-(a0 * s)) := by
    calc (1 - a) ^ s ≤ (Real.exp (-a)) ^ s :=
          pow_le_pow_left₀ h1a (by linarith [Real.add_one_le_exp (-a)]) s
      _ = Real.exp (s * (-a)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(a0 * s)) := by
          apply Real.exp_le_exp.2
          have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          nlinarith
  have hsb : (s : ℝ) * b ≤ s * ((Fintype.card F : ℝ)⁻¹) ^ d :=
    mul_le_mul_of_nonneg_left hbR (Nat.cast_nonneg s)
  linarith
end ZamirInversion581.Mult.ZI.FAA
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FAA
open ZamirInversion581.Mult ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem sum_isUnit' (m : ℕ) (f : Matrix (Fin m) (Fin m) F → ℝ) (h : Matrix (Fin m) (Fin m) F → ℝ)
    (hh : ∀ Y, h Y = if IsUnit Y then f Y else 0) :
    (∑ Y, h Y) = ∑ g : Matrix.GeneralLinearGroup (Fin m) F, f (g : Matrix (Fin m) (Fin m) F) := by
  classical
  simp_rw [hh]
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun Y : Matrix (Fin m) (Fin m) F => IsUnit Y) =
      (Finset.univ : Finset (Matrix.GeneralLinearGroup (Fin m) F)).map
        ⟨Units.val, Units.val_injective⟩ := by
    ext Y
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, u, rfl⟩; exact ⟨u, Finset.mem_univ _, rfl⟩
    · rintro ⟨u, -, rfl⟩; exact ⟨Finset.mem_univ _, u.isUnit⟩
  rw [this, Finset.sum_map]
  rfl
theorem card_GL_eq (m : ℕ) :
    (Fintype.card (Matrix.GeneralLinearGroup (Fin m) F) : ℝ) =
      gammaN m F * Fintype.card (Matrix (Fin m) (Fin m) F) := by
  classical
  have h1 := sum_isUnit' (F := F) m (fun _ => (1 : ℝ)) (fun Y => if IsUnit Y then 1 else 0)
    (fun Y => rfl)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  rw [← h1, ← F23.unifProb_isUnit m]
  unfold unifProb
  have hN : (0 : ℝ) < Fintype.card (Matrix (Fin m) (Fin m) F) := by
    exact_mod_cast Fintype.card_pos
  rw [div_mul_cancel₀ _ hN.ne', Finset.sum_boole]
  congr 2
  ext Y
  simp
theorem amp_success_aux (I : InversionOracle F) (m : ℕ) (ε δ : ℝ) (s r d : ℕ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hs : (8 / ε) * Real.log (3 / δ) ≤ (s : ℝ))
    (hr : 192 / (ε * δ) ≤ (Fintype.card F : ℝ) ^ (2 * r))
    (hd : 3 * (s : ℝ) / δ ≤ (Fintype.card F : ℝ) ^ d)
    (hI : ε ≤ inverterSuccess I m) :
    1 - δ ≤ inverterSuccess (ampOracle I s r d) m := by
  classical
  set q : ℝ := ((Fintype.card F : ℕ) : ℝ) with hq
  set f := fS I m with hf
  set g := (rankOneWalk (F := F) (n := m))^[r] f with hg
  set N : ℝ := ((Fintype.card (Matrix (Fin m) (Fin m) F) : ℕ) : ℝ) with hN
  set G : ℝ := ((Fintype.card (Matrix.GeneralLinearGroup (Fin m) F) : ℕ) : ℝ) with hG
  set ε' := inverterSuccess I m with hε'
  set α := unifMean f with hα
  set Q : ℝ := q ^ (2 * r) with hQ
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast Fintype.card_pos
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hG0 : 0 < G := by rw [hG]; exact_mod_cast Fintype.card_pos
  have hQ0 : 0 < Q := by positivity
  have hGN : G = gammaN m F * N := card_GL_eq m
  have hgam : (1 : ℝ) / 4 ≤ gammaN m F := F23.quarter_le_gammaN m
  have hNG : N ≤ 4 * G := by
    have := mul_le_mul_of_nonneg_right hgam hN0.le
    rw [hGN]; linarith
  have hsumf : ∑ Y, f Y = G * ε' := by
    rw [sum_isUnit' m (fun Y => (I m Y Y⁻¹).toReal) f (fun Y => by
      rw [hf]; unfold fS fE; split_ifs <;> simp)]
    rw [hε', inverterSuccess, unifMean, ← hG, mul_div_cancel₀ _ hG0.ne']
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.coe_units_inv]
  have hαe : α = G * ε' / N := by rw [hα, unifMean, hsumf]
  have hε'0 : 0 < ε' := lt_of_lt_of_le hε hI
  have hα0 : 0 < α := by rw [hαe]; exact div_pos (mul_pos hG0 hε'0) hN0
  have hαε : ε / 4 ≤ α := by
    have h1 := mul_le_mul_of_nonneg_left hI hG0.le
    have h2 := mul_le_mul_of_nonneg_right hgam hN0.le
    have h3 : N / 4 * ε ≤ G * ε := mul_le_mul_of_nonneg_right (by rw [hGN]; linarith) hε.le
    rw [hαe, le_div_iff₀ hN0]; linarith
  have hmean : unifMean g = α := F24.mean_iterate_walk f r
  have hvar : unifVar g ≤ Q⁻¹ * α :=
    (F24.var_iterate_walk_le f r).trans
      (mul_le_mul_of_nonneg_left (F24.unifVar_le_of_unit f (fS_bounds I m)) (by positivity))
  set bad := Finset.univ.filter fun Y => g Y < α / 2 with hbad
  set B : ℝ := (bad.card : ℝ) with hB
  have hcheb : B * (α / 2) ^ 2 ≤ N * unifVar g := by
    have e : N * unifVar g = ∑ Y, (g Y - α) ^ 2 := by
      rw [unifVar, unifMean, hmean, hN, mul_div_cancel₀ _ (by rw [← hN]; exact hN0.ne')]
    rw [e, hB]
    calc (bad.card : ℝ) * (α / 2) ^ 2 = ∑ Y ∈ bad, (α / 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ Y ∈ bad, (g Y - α) ^ 2 := by
          refine Finset.sum_le_sum fun Y hY => ?_
          rw [hbad, Finset.mem_filter] at hY
          have h1 : α / 2 ≤ α - g Y := by linarith [hY.2]
          have h2 : 0 ≤ α / 2 := by linarith
          calc (α / 2) ^ 2 ≤ (α - g Y) ^ 2 := pow_le_pow_left₀ h2 h1 2
            _ = (g Y - α) ^ 2 := by ring
      _ ≤ ∑ Y, (g Y - α) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun Y _ _ => sq_nonneg _)
  have hBα : B * α ≤ 4 * N / Q := by
    have h1 : B * (α / 2) ^ 2 ≤ N * (Q⁻¹ * α) :=
      hcheb.trans (mul_le_mul_of_nonneg_left hvar hN0.le)
    rw [le_div_iff₀ hQ0]
    have h2 : B * α * α ≤ 4 * N * Q⁻¹ * α := by linarith
    have h3 : B * α ≤ 4 * N * Q⁻¹ := le_of_mul_le_mul_right h2 hα0
    calc B * α * Q ≤ 4 * N * Q⁻¹ * Q := mul_le_mul_of_nonneg_right h3 hQ0.le
      _ = 4 * N := by field_simp
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBG : B ≤ G * δ / 3 := by
    have hQε : 192 ≤ Q * (ε * δ) := by
      rw [div_le_iff₀ (by positivity)] at hr; linarith
    have h1 : B * (G * ε') * Q ≤ 4 * N * N := by
      have := hBα
      rw [hαe, le_div_iff₀ hQ0] at this
      have e : B * (G * ε' / N) * Q * N = B * (G * ε') * Q := by field_simp
      have := mul_le_mul_of_nonneg_right this hN0.le
      rw [e] at this
      linarith
    have h2 : B * G * ε * Q ≤ 64 * G * G := by
      have hBGQ : 0 ≤ B * G * Q := mul_nonneg (mul_nonneg hB0 hG0.le) hQ0.le
      have := mul_le_mul_of_nonneg_left hI hBGQ
      have hNN : N * N ≤ (4 * G) * (4 * G) := mul_le_mul hNG hNG hN0.le (by linarith)
      linarith
    have h3 : B * ε * Q ≤ 64 * G := by
      have : G * (B * ε * Q) ≤ G * (64 * G) := by linarith
      exact le_of_mul_le_mul_left this hG0
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have : B * 192 ≤ B * (Q * (ε * δ)) := mul_le_mul_of_nonneg_left hQε hB0
    have h4 := mul_le_mul_of_nonneg_right h3 hδ.le
    linarith
  have hexp : Real.exp (-(ε / 8 * s)) ≤ δ / 3 := by
    have hl : Real.log (3 / δ) ≤ ε / 8 * s := by
      have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ ε / 8)
      rw [← mul_assoc, show ε / 8 * (8 / ε) = 1 by field_simp, one_mul] at this
      exact this
    calc Real.exp (-(ε / 8 * s)) ≤ Real.exp (-Real.log (3 / δ)) := Real.exp_le_exp.2 (by linarith)
      _ = δ / 3 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hsd : (s : ℝ) * (q⁻¹) ^ d ≤ δ / 3 := by
    have hqd : 0 < q ^ d := by positivity
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hqd]
    rw [div_le_iff₀ hδ] at hd
    linarith
  set c : ℝ := 1 - 2 * δ / 3 with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  set P : Matrix (Fin m) (Fin m) F → ℝ := fun Y => (ampOut I m s r d Y Y⁻¹).toReal with hP
  have hpt : ∀ Y : Matrix (Fin m) (Fin m) F,
      (if IsUnit Y then c else 0) - (if g Y < α / 2 then c else 0) ≤
        (if IsUnit Y then P Y else 0) := by
    intro Y
    by_cases hY : IsUnit Y
    · by_cases hb : g Y < α / 2
      · rw [if_pos hY, if_pos hb, if_pos hY, sub_self]; exact ENNReal.toReal_nonneg
      · rw [if_pos hY, if_neg hb, if_pos hY, sub_zero]
        have hgood := good_input I m s r d Y hY (ε / 8) (by
          show ε / 8 ≤ g Y
          linarith)
        show c ≤ (ampOut I m s r d Y Y⁻¹).toReal
        rw [hc]; linarith
    · rw [if_neg hY, if_neg hY]
      split_ifs <;> linarith
  have hsumP : ∑ g' : Matrix.GeneralLinearGroup (Fin m) F,
      (ampOracle I s r d m (g' : Matrix (Fin m) (Fin m) F)
        ((g'⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F)).toReal =
      ∑ Y, (if IsUnit Y then P Y else 0) := by
    rw [sum_isUnit' m P (fun Y => if IsUnit Y then P Y else 0) (fun Y => rfl)]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [Matrix.coe_units_inv]; rfl
  have hlow : c * G - c * B ≤ ∑ Y, (if IsUnit Y then P Y else 0) := by
    have e1 : ∑ Y : Matrix (Fin m) (Fin m) F, (if IsUnit Y then c else 0) = c * G := by
      rw [sum_isUnit' m (fun _ => c) (fun Y => if IsUnit Y then c else 0) (fun Y => rfl),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hG, mul_comm]
    have e2 : ∑ Y : Matrix (Fin m) (Fin m) F, (if g Y < α / 2 then c else 0) = c * B := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hB, hbad, mul_comm]
    rw [← e1, ← e2, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun Y _ => hpt Y
  have hfin : inverterSuccess (ampOracle I s r d) m = (∑ Y, (if IsUnit Y then P Y else 0)) / G := by
    rw [inverterSuccess, unifMean, hsumP]
  rw [hfin, le_div_iff₀ hG0]
  have : c * B ≤ c * (G * δ / 3) := mul_le_mul_of_nonneg_left hBG hc0
  rw [hc] at this hlow
  have := mul_nonneg hG0.le (sq_nonneg δ)
  linarith
end ZamirInversion581.Mult.ZI.FAA
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem amp_success (I : InversionOracle F) (m : ℕ) (ε δ : ℝ) (s r d : ℕ)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hs : (8 / ε) * Real.log (3 / δ) ≤ (s : ℝ))
    (hr : 192 / (ε * δ) ≤ (Fintype.card F : ℝ) ^ (2 * r))
    (hd : 3 * (s : ℝ) / δ ≤ (Fintype.card F : ℝ) ^ d)
    (hI : ε ≤ inverterSuccess I m) :
    1 - δ ≤ inverterSuccess (ampOracle I s r d) m :=
  FAA.amp_success_aux I m ε δ s r d hε hδ hδ2 hs hr hd hI
end ZamirInversion581.Mult.ZI
end


