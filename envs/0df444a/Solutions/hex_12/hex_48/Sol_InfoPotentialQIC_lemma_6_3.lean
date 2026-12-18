-- Prove2me | solution 1 for InfoPotentialQIC.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:17:09.846375+00:00
-- url     : https://prove2.me/submissions/88c7fa04-207b-4559-97a5-2d7d155bb5f4

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC.Aux63

open InfoPotentialQIC

variable {X Y O : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The pure protocol run on an input-embedded vector is the input-embedded safe run. -/
theorem toPure_run (x : X) (y : Y) : ∀ {A B : Reg} (s : Steps X Y O A B) (A' B' : Reg)
    (eA : A' ≃ X × A) (eB : B' ≃ Y × B) (ψ : A × B → ℂ),
    ∃ (eA' : (s.toPure A' B' eA eB).finA ≃ X × s.finA)
      (eB' : (s.toPure A' B' eA eB).finB ≃ Y × s.finB),
      (∀ p, (s.toPure A' B' eA eB).run () ()
          (fun r => if (eA r.1).1 = x ∧ (eB r.2).1 = y then ψ ((eA r.1).2, (eB r.2).2) else 0) p =
        if (eA' p.1).1 = x ∧ (eB' p.2).1 = y then s.run x y ψ ((eA' p.1).2, (eB' p.2).2) else 0) ∧
      (∀ o b1 b2, (s.toPure A' B' eA eB).finalMeas () o b1 b2 =
        if (eB' b1).1 = (eB' b2).1 then s.finalMeas (eB' b1).1 o (eB' b1).2 (eB' b2).2 else 0)
  | _, _, .done E, A', B', eA, eB, ψ => ⟨eA, eB, fun p => rfl, fun o b1 b2 => rfl⟩
  | _, _, .alice W q U rest, A', B', eA, eB, ψ => by
      obtain ⟨eA', eB', h1, h2⟩ := toPure_run x y rest (Reg.of (X × W)) (Reg.of (B' × Fin (2 ^ q)))
        (Equiv.refl _) ((Equiv.prodCongr eB (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
        (fun p => ∑ a, U x (p.1, p.2.2) a * ψ (a, p.2.1))
      refine ⟨eA', eB', fun p => ?_, h2⟩
      refine Eq.trans ?_ (h1 p)
      simp only [Steps.toPure, Steps.run]
      congr 1
      funext r
      simp only [Equiv.refl_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodAssoc_apply]
      rw [← Equiv.sum_comp eA.symm]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      by_cases hx : r.1.1 = x <;> by_cases hy : (eB r.2.1).1 = y
      · simp [hx, hy]
      · simp [hy]
      · simp only [hx, hy, and_true, if_false]
        apply Finset.sum_eq_zero
        intro x' _
        apply Finset.sum_eq_zero
        intro a _
        by_cases h : r.1.1 = x'
        · subst h; simp [hx]
        · simp [h]
      · simp only [hx, hy, and_false, if_false]
        apply Finset.sum_eq_zero
        intro x' _
        apply Finset.sum_eq_zero
        intro a _
        simp [hy]
  | _, _, .bob W q U rest, A', B', eA, eB, ψ => by
      obtain ⟨eA', eB', h1, h2⟩ := toPure_run x y rest (Reg.of (A' × Fin (2 ^ q))) (Reg.of (Y × W))
        ((Equiv.prodCongr eA (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)) (Equiv.refl _)
        (fun p => ∑ b, U y (p.2, p.1.2) b * ψ (p.1.1, b))
      refine ⟨eA', eB', fun p => ?_, h2⟩
      refine Eq.trans ?_ (h1 p)
      simp only [Steps.toPure, Steps.run]
      congr 1
      funext r
      simp only [Equiv.refl_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodAssoc_apply]
      rw [← Equiv.sum_comp eB.symm]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      by_cases hx : (eA r.1.1).1 = x <;> by_cases hy : r.2.1 = y
      · simp [hx, hy]
      · simp only [hx, hy, and_false, if_false]
        apply Finset.sum_eq_zero
        intro y' _
        apply Finset.sum_eq_zero
        intro b _
        by_cases h : r.2.1 = y'
        · subst h; simp [hy]
        · simp [h]
      · simp [hx]
      · simp [hx]

theorem finalMeas_valid [Fintype O] : ∀ {A B : Reg} (s : Steps X Y O A B), s.IsValid →
    ∀ y, (∀ o, (s.finalMeas y o).PosSemidef) ∧ ∑ o, s.finalMeas y o = 1
  | _, _, .done E, h => h
  | _, _, .alice _ _ _ rest, h => finalMeas_valid rest h.2
  | _, _, .bob _ _ _ rest, h => finalMeas_valid rest h.2

/-- An isometry preserves the squared norm, written with sums. -/
theorem isometry_normSq {A K : Type} [Fintype A] [DecidableEq A] [Fintype K] (U : Matrix K A ℂ)
    (hU : Uᴴ * U = 1) (v : A → ℂ) : ∑ k, ‖∑ a, U k a * v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  have h1 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  have h2 : ∀ w : K → ℂ, ((star w ⬝ᵥ w : ℂ)).re = ∑ k, ‖w k‖ ^ 2 := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h3 : ∀ w : A → ℂ, ((star w ⬝ᵥ w : ℂ)).re = ∑ a, ‖w a‖ ^ 2 := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← h3 v, ← h1, h2]
  rfl

theorem run_norm [Fintype O] (x : X) (y : Y) : ∀ {A B : Reg} (s : Steps X Y O A B), s.IsValid →
    ∀ ψ : A × B → ℂ, ∑ p, ‖s.run x y ψ p‖ ^ 2 = ∑ p, ‖ψ p‖ ^ 2
  | _, _, .done E, _, ψ => rfl
  | _, _, .alice W q U rest, h, ψ => by
      have hU := h.1 x
      refine (run_norm x y rest h.2 _).trans ?_
      calc ∑ p : W × (_ × Fin (2 ^ q)), ‖∑ a, U x (p.1, p.2.2) a * ψ (a, p.2.1)‖ ^ 2
          = ∑ b, ∑ k : W × Fin (2 ^ q), ‖∑ a, U x k a * ψ (a, b)‖ ^ 2 := by
            simp only [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
        _ = ∑ b, ∑ a, ‖ψ (a, b)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro b _
            exact isometry_normSq (U x) hU (fun a => ψ (a, b))
        _ = ∑ p, ‖ψ p‖ ^ 2 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
  | _, _, .bob W q U rest, h, ψ => by
      have hU := h.1 y
      refine (run_norm x y rest h.2 _).trans ?_
      calc ∑ p : (_ × Fin (2 ^ q)) × W, ‖∑ b, U y (p.2, p.1.2) b * ψ (p.1.1, b)‖ ^ 2
          = ∑ a, ∑ k : W × Fin (2 ^ q), ‖∑ b, U y k b * ψ (a, b)‖ ^ 2 := by
            simp only [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
        _ = ∑ a, ∑ b, ‖ψ (a, b)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro a _
            exact isometry_normSq (U y) hU (fun b => ψ (a, b))
        _ = ∑ p, ‖ψ p‖ ^ 2 := by
            rw [Fintype.sum_prod_type]

theorem reindex_sum {A' B' A B : Type} [Fintype A'] [Fintype B'] [Fintype A] [Fintype B]
    (eA : A' ≃ X × A) (eB : B' ≃ Y × B) (x : X) (y : Y) (ψ : A × B → ℂ) (E : Y → Matrix B B ℂ) :
    (∑ p : A' × B', ∑ b2 : B',
      conj (if (eA p.1).1 = x ∧ (eB p.2).1 = y then ψ ((eA p.1).2, (eB p.2).2) else 0) *
        (if (eB p.2).1 = (eB b2).1 then E (eB p.2).1 (eB p.2).2 (eB b2).2 else 0) *
        (if (eA p.1).1 = x ∧ (eB b2).1 = y then ψ ((eA p.1).2, (eB b2).2) else 0)) =
    ∑ p : A × B, ∑ b' : B, conj (ψ p) * E y p.2 b' * ψ (p.1, b') := by
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_equiv eA _ (fun q : X × A => ∑ b1 : B', ∑ b2 : B',
      conj (if q.1 = x ∧ (eB b1).1 = y then ψ (q.2, (eB b1).2) else 0) *
        (if (eB b1).1 = (eB b2).1 then E (eB b1).1 (eB b1).2 (eB b2).2 else 0) *
        (if q.1 = x ∧ (eB b2).1 = y then ψ (q.2, (eB b2).2) else 0)) (fun a' => rfl)]
  have inner : ∀ q : X × A, (∑ b1 : B', ∑ b2 : B',
      conj (if q.1 = x ∧ (eB b1).1 = y then ψ (q.2, (eB b1).2) else 0) *
        (if (eB b1).1 = (eB b2).1 then E (eB b1).1 (eB b1).2 (eB b2).2 else 0) *
        (if q.1 = x ∧ (eB b2).1 = y then ψ (q.2, (eB b2).2) else 0)) =
      ∑ r1 : Y × B, ∑ r2 : Y × B,
        conj (if q.1 = x ∧ r1.1 = y then ψ (q.2, r1.2) else 0) *
          (if r1.1 = r2.1 then E r1.1 r1.2 r2.2 else 0) *
          (if q.1 = x ∧ r2.1 = y then ψ (q.2, r2.2) else 0) := by
    intro q
    rw [Fintype.sum_equiv eB _ (fun r1 : Y × B => ∑ b2 : B',
        conj (if q.1 = x ∧ r1.1 = y then ψ (q.2, r1.2) else 0) *
          (if r1.1 = (eB b2).1 then E r1.1 r1.2 (eB b2).2 else 0) *
          (if q.1 = x ∧ (eB b2).1 = y then ψ (q.2, (eB b2).2) else 0)) (fun b1 => rfl)]
    apply Finset.sum_congr rfl
    intro r1 _
    exact Fintype.sum_equiv eB _ _ (fun b2 => rfl)
  simp only [inner]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single y]
    · apply Finset.sum_congr rfl
      intro b _
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single y]
      · simp
      · intro y2 hy2
        simp [hy2]
    · intro y1 hy1
      simp [hy1]
  · intro x1 hx1
    simp [hx1]

/-- `Pr[P(x,y) = o] = Re ⟨ψ_xy, (I ⊗ E_{y,o}) ψ_xy⟩` for the safe workspace state. -/
theorem outputProb_eq [Fintype O] (P : SafeProtocol X Y O) (x : X) (y : Y) (o : O) :
    P.toPure.outputProb x y o =
      (∑ p : P.steps.finA × P.steps.finB, ∑ b' : P.steps.finB,
        conj (P.finalState x y p) * P.steps.finalMeas y o p.2 b' *
          P.finalState x y (p.1, b')).re := by
  obtain ⟨eA', eB', h1, h2⟩ := toPure_run x y P.steps (Reg.of (X × P.A0)) (Reg.of (Y × P.B0))
    (Equiv.refl _) (Equiv.refl _) P.θ
  unfold PureProtocol.outputProb
  congr 1
  have hfv : ∀ p, P.toPure.finalVec x y p = if (eA' p.1).1 = x ∧ (eB' p.2).1 = y then
      P.finalState x y ((eA' p.1).2, (eB' p.2).2) else 0 := fun p => h1 p
  have hM : ∀ b1 b2, P.toPure.steps.finalMeas () o b1 b2 =
      if (eB' b1).1 = (eB' b2).1 then P.steps.finalMeas (eB' b1).1 o (eB' b1).2 (eB' b2).2
      else 0 := fun b1 b2 => h2 o b1 b2
  simp only [hfv, hM]
  exact reindex_sum eA' eB' x y (P.finalState x y) (fun y' => P.steps.finalMeas y' o)

/-- The pre-inner product induced by a positive semidefinite matrix. -/
noncomputable def psdCore {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    PreInnerProductSpace.Core ℂ (n → ℂ) where
  inner x y := (M *ᵥ y) ⬝ᵥ star x
  conj_inner_symm x y := by
    rw [dotProduct_comm, star_dotProduct, starRingEnd_apply, star_star,
      star_mulVec, dotProduct_comm (M *ᵥ y), dotProduct_mulVec, hM.isHermitian.eq]
  re_inner_nonneg x := dotProduct_comm _ (star x) ▸ hM.re_dotProduct_nonneg x
  add_left := by simp only [star_add, dotProduct_add, forall_const]
  smul_left _ _ _ := by rw [← smul_eq_mul, ← dotProduct_smul, starRingEnd_apply, ← star_smul]

/-- Cauchy–Schwarz for a positive semidefinite matrix. -/
theorem cs_psd {n : Type} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) (v w : n → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ w)‖ ^ 2 ≤ (star v ⬝ᵥ (M *ᵥ v)).re * (star w ⬝ᵥ (M *ᵥ w)).re := by
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (n → ℂ) _ _ _ (psdCore M hM) v w
  have hsym := (psdCore M hM).conj_inner_symm w v
  change ‖(M *ᵥ w) ⬝ᵥ star v‖ * ‖(M *ᵥ v) ⬝ᵥ star w‖ ≤
    RCLike.re ((M *ᵥ v) ⬝ᵥ star v) * RCLike.re ((M *ᵥ w) ⬝ᵥ star w) at h
  change (starRingEnd ℂ) ((M *ᵥ w) ⬝ᵥ star v) = (M *ᵥ v) ⬝ᵥ star w at hsym
  rw [← hsym, Complex.norm_conj, dotProduct_comm (M *ᵥ w), dotProduct_comm (M *ᵥ v),
    dotProduct_comm (M *ᵥ w)] at h
  rw [sq]
  exact h

theorem braket_eq_dot {n : Type} [Fintype n] (v w : n → ℂ) : braket v w = star v ⬝ᵥ w := by
  simp [braket, dotProduct]

theorem vnorm_eq {n : Type} [Fintype n] (v : n → ℂ) :
    vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

theorem braket_eq_inner {n : Type} [Fintype n] (v w : n → ℂ) :
    braket v w = inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ n) (WithLp.toLp 2 w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, braket_eq_dot, dotProduct_comm]

theorem re_dot_self {n : Type} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem applyLocal_eq {A B : Type} [Fintype A] [Fintype B] (UA : Matrix A A ℂ)
    (UB : Matrix B B ℂ) (ψ : A × B → ℂ) : applyLocal UA UB ψ = (UA ⊗ₖ UB) *ᵥ ψ := by
  ext ⟨a, b⟩
  simp only [applyLocal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]

theorem bob_form_eq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (F : Matrix B B ℂ)
    (ψ φ : A × B → ℂ) :
    (∑ p : A × B, ∑ b' : B, conj (ψ p) * F p.2 b' * φ (p.1, b')) =
      star ψ ⬝ᵥ (((1 : Matrix A A ℂ) ⊗ₖ F) *ᵥ φ) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Pi.star_apply, Complex.star_def, ite_mul, one_mul, zero_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b' _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- The numerical core: `√(a(1-b)) + √((1-a)b) ≤ 2√(ε(1-ε))` for `a, b ∈ [0, ε]`, `ε < 1/2`. -/
theorem num_ineq (a b ε : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ ε) (hb : b ≤ ε)
    (hε : ε < 1 / 2) :
    Real.sqrt (a * (1 - b)) + Real.sqrt ((1 - a) * b) ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  have h1b : 0 ≤ 1 - b := by linarith
  have h1a : 0 ≤ 1 - a := by linarith
  rw [Real.sqrt_mul ha0, Real.sqrt_mul h1a]
  set p := Real.sqrt a
  set q := Real.sqrt b
  set p' := Real.sqrt (1 - a)
  set q' := Real.sqrt (1 - b)
  have hp : p ^ 2 = a := Real.sq_sqrt ha0
  have hq : q ^ 2 = b := Real.sq_sqrt hb0
  have hp' : p' ^ 2 = 1 - a := Real.sq_sqrt h1a
  have hq' : q' ^ 2 = 1 - b := Real.sq_sqrt h1b
  have hpos : 0 ≤ p * q' + p' * q := by positivity
  have hsq : (p * q' + p' * q) ^ 2 ≤ 4 * (ε * (1 - ε)) := by
    nlinarith [sq_nonneg (p * p' - q * q'), mul_nonneg (by linarith : (0:ℝ) ≤ 2 * ε - (a + b))
      (by linarith : (0:ℝ) ≤ 2 - 2 * ε - (a + b))]
  have h4 : 2 * Real.sqrt (ε * (1 - ε)) = Real.sqrt (4 * (ε * (1 - ε))) := by
    rw [Real.sqrt_mul (show (0:ℝ) ≤ 4 by norm_num) (ε * (1 - ε)), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h4]
  exact Real.le_sqrt_of_sq_le hsq

/-- The two-outcome distinguishing bound. -/
theorem main_est {n : Type} [Fintype n] [DecidableEq n] (Pt Pf : Matrix n n ℂ)
    (hPt : Pt.PosSemidef) (hPf : Pf.PosSemidef) (hsum : Pt + Pf = 1) (ψ φ : n → ℂ)
    (hψ : (star ψ ⬝ᵥ ψ).re = 1) (hφ : (star φ ⬝ᵥ φ).re = 1) (ε : ℝ) (hε : ε < 1 / 2)
    (ha : (star ψ ⬝ᵥ (Pt *ᵥ ψ)).re ≤ ε) (hb : (star φ ⬝ᵥ (Pf *ᵥ φ)).re ≤ ε) :
    ‖star ψ ⬝ᵥ φ‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  set a := (star ψ ⬝ᵥ (Pt *ᵥ ψ)).re with ha_def
  set b := (star φ ⬝ᵥ (Pf *ᵥ φ)).re with hb_def
  have ha0 : 0 ≤ a := hPt.re_dotProduct_nonneg ψ
  have hb0 : 0 ≤ b := hPf.re_dotProduct_nonneg φ
  have hsplit : ∀ v w : n → ℂ, star v ⬝ᵥ w = star v ⬝ᵥ (Pt *ᵥ w) + star v ⬝ᵥ (Pf *ᵥ w) := by
    intro v w
    rw [← dotProduct_add, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
  have hψf : (star ψ ⬝ᵥ (Pf *ᵥ ψ)).re = 1 - a := by
    have := congrArg Complex.re (hsplit ψ ψ)
    rw [Complex.add_re] at this
    linarith
  have hφt : (star φ ⬝ᵥ (Pt *ᵥ φ)).re = 1 - b := by
    have := congrArg Complex.re (hsplit φ φ)
    rw [Complex.add_re] at this
    linarith
  have h1 := cs_psd Pt hPt ψ φ
  have h2 := cs_psd Pf hPf ψ φ
  rw [hφt] at h1
  rw [hψf] at h2
  have e1 : ‖star ψ ⬝ᵥ (Pt *ᵥ φ)‖ ≤ Real.sqrt (a * (1 - b)) := Real.le_sqrt_of_sq_le h1
  have e2 : ‖star ψ ⬝ᵥ (Pf *ᵥ φ)‖ ≤ Real.sqrt ((1 - a) * b) := Real.le_sqrt_of_sq_le h2
  calc ‖star ψ ⬝ᵥ φ‖ = ‖star ψ ⬝ᵥ (Pt *ᵥ φ) + star ψ ⬝ᵥ (Pf *ᵥ φ)‖ := by rw [← hsplit]
    _ ≤ ‖star ψ ⬝ᵥ (Pt *ᵥ φ)‖ + ‖star ψ ⬝ᵥ (Pf *ᵥ φ)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (a * (1 - b)) + Real.sqrt ((1 - a) * b) := add_le_add e1 e2
    _ ≤ 2 * Real.sqrt (ε * (1 - ε)) := num_ineq a b ε ha0 hb0 ha hb hε

theorem dot_unitary {n : Type} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (hK : Kᴴ * K = 1)
    (v w : n → ℂ) : star (K *ᵥ v) ⬝ᵥ (K *ᵥ w) = star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hK, Matrix.one_mulVec]

theorem dot_conj {n : Type} [Fintype n] (K M : Matrix n n ℂ) (v w : n → ℂ) :
    star (K *ᵥ v) ⬝ᵥ (M *ᵥ w) = star v ⬝ᵥ ((Kᴴ * M) *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

end InfoPotentialQIC.Aux63

open InfoPotentialQIC InfoPotentialQIC.Aux63 in
theorem solution (ε : ℝ) (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (P : SafeProtocol Bool Bool Bool)
    (hP : P.IsValid) (hc : P.ComputesWithin AND ε)
    (UA : Matrix P.steps.finA P.steps.finA ℂ) (UB : Matrix P.steps.finB P.steps.finB ℂ)
    (hUA : IsUnitaryMat UA) (hUB : IsUnitaryMat UB)
    (hηζ : vnorm (P.corrected UA UB false true - P.corrected UA UB true false) ≤
      2 * Real.sqrt (6 * P.QIC mu0)) :
    0 < gammaErr ε ∧
    ‖braket (P.corrected UA UB false true) (P.corrected UA UB true true)‖ ≤ 1 - gammaErr ε ∧
    ‖braket (P.corrected UA UB true true) (P.corrected UA UB true false)‖ ≤
      1 - gammaErr ε + 2 * Real.sqrt (6 * P.QIC mu0) ∧
    Real.sqrt (2 * gammaErr ε) ≤
      vnorm (P.corrected UA UB true true - P.corrected UA UB false true) ∧
    max 0 (Real.sqrt (2 * gammaErr ε) - 2 * Real.sqrt (6 * P.QIC mu0)) ≤
      vnorm (P.corrected UA UB true true - P.corrected UA UB true false) ∧
    (P.QIC mu0 ≤ gammaErr ε ^ 2 / 96 →
      (braket (P.corrected UA UB true true) (P.corrected UA UB true false)).re ≤
          ‖braket (P.corrected UA UB true true) (P.corrected UA UB true false)‖ ∧
        ‖braket (P.corrected UA UB true true) (P.corrected UA UB true false)‖ ≤
          1 - gammaErr ε / 2 ∧
        Real.sqrt (gammaErr ε) ≤
          vnorm (P.corrected UA UB true true - P.corrected UA UB true false)) := by
  -- Bob's final measurement for `y = 1`
  obtain ⟨hpsd, hsum⟩ := finalMeas_valid P.steps hP.2 true
  set Et := P.steps.finalMeas true true with hEt
  set Ef := P.steps.finalMeas true false with hEf
  have hEtEf : Et + Ef = 1 := by rw [← hsum, Fintype.sum_bool]
  set Pt : Matrix (P.steps.finA × P.steps.finB) (P.steps.finA × P.steps.finB) ℂ :=
    (1 : Matrix P.steps.finA P.steps.finA ℂ) ⊗ₖ Et with hPt_def
  set Pf : Matrix (P.steps.finA × P.steps.finB) (P.steps.finA × P.steps.finB) ℂ :=
    (1 : Matrix P.steps.finA P.steps.finA ℂ) ⊗ₖ Ef with hPf_def
  have hPt : Pt.PosSemidef := Matrix.PosSemidef.kronecker Matrix.PosSemidef.one (hpsd true)
  have hPf : Pf.PosSemidef := Matrix.PosSemidef.kronecker Matrix.PosSemidef.one (hpsd false)
  have hPsum : Pt + Pf = 1 := by
    rw [hPt_def, hPf_def, ← Matrix.kronecker_add, hEtEf, Matrix.one_kronecker_one]
  -- unit norms of the final states
  have hunit : ∀ x y, (star (P.finalState x y) ⬝ᵥ P.finalState x y).re = 1 := by
    intro x y
    rw [re_dot_self]
    exact (run_norm x y P.steps hP.2 P.θ).trans hP.1
  -- correctness on `01` and `11`
  have hcorr01 : (star (P.finalState false true) ⬝ᵥ (Pt *ᵥ P.finalState false true)).re ≤ ε := by
    have h := hc false true
    unfold PureProtocol.errorProb at h
    have hf : (Finset.univ.filter (fun o : Bool => o ≠ AND false true)) = {true} := by decide
    rw [hf, Finset.sum_singleton, outputProb_eq, bob_form_eq] at h
    exact h
  have hcorr11 : (star (P.finalState true true) ⬝ᵥ (Pf *ᵥ P.finalState true true)).re ≤ ε := by
    have h := hc true true
    unfold PureProtocol.errorProb at h
    have hf : (Finset.univ.filter (fun o : Bool => o ≠ AND true true)) = {false} := by decide
    rw [hf, Finset.sum_singleton, outputProb_eq, bob_form_eq] at h
    exact h
  -- the corrected states
  have hcorr : ∀ x y, P.corrected UA UB x y =
      ((if x then UA else 1) ⊗ₖ (if y then UB else 1)) *ᵥ P.finalState x y :=
    fun x y => applyLocal_eq _ _ _
  have hkU : ∀ (A' : Matrix P.steps.finA P.steps.finA ℂ) (B' : Matrix P.steps.finB P.steps.finB ℂ),
      A'ᴴ * A' = 1 → B'ᴴ * B' = 1 → (A' ⊗ₖ B')ᴴ * (A' ⊗ₖ B') = 1 := by
    intro A' B' hA' hB'
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA', hB',
      Matrix.one_kronecker_one]
  have h1U : (1 : Matrix P.steps.finA P.steps.finA ℂ)ᴴ * 1 = 1 := by simp
  have h1U' : (1 : Matrix P.steps.finB P.steps.finB ℂ)ᴴ * 1 = 1 := by simp
  set η := P.corrected UA UB false true with hη_def
  set ξ := P.corrected UA UB true true with hξ_def
  set ζ := P.corrected UA UB true false with hζ_def
  have hη : η = ((1 : Matrix P.steps.finA P.steps.finA ℂ) ⊗ₖ UB) *ᵥ P.finalState false true := by
    rw [hη_def, hcorr]; simp
  have hξ : ξ = (UA ⊗ₖ UB) *ᵥ P.finalState true true := by
    rw [hξ_def, hcorr]; simp
  have hζ : ζ = (UA ⊗ₖ (1 : Matrix P.steps.finB P.steps.finB ℂ)) *ᵥ P.finalState true false := by
    rw [hζ_def, hcorr]; simp
  -- the key overlap
  set φ := (UA ⊗ₖ (1 : Matrix P.steps.finB P.steps.finB ℂ)) *ᵥ P.finalState true true with hφ_def
  have hηξ : braket η ξ = star (P.finalState false true) ⬝ᵥ φ := by
    rw [braket_eq_dot, hη, hξ, dot_conj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUB.1, hφ_def]
  have hφn : (star φ ⬝ᵥ φ).re = 1 := by
    rw [hφ_def, dot_unitary _ (hkU _ _ hUA.1 h1U'), hunit]
  have hφf : (star φ ⬝ᵥ (Pf *ᵥ φ)).re ≤ ε := by
    have e : star φ ⬝ᵥ (Pf *ᵥ φ) = star (P.finalState true true) ⬝ᵥ
        (Pf *ᵥ P.finalState true true) := by
      rw [hφ_def, Matrix.mulVec_mulVec, dot_conj, ← Matrix.mul_assoc,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPf_def,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        hUA.1]
      simp only [Matrix.mul_one]
    rw [e]
    exact hcorr11
  have hkey : ‖braket η ξ‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
    rw [hηξ]
    exact main_est Pt Pf hPt hPf hPsum _ φ (hunit false true) hφn ε hε hcorr01 hφf
  -- Euclidean reformulation
  set H : EuclideanSpace ℂ (P.steps.finA × P.steps.finB) := WithLp.toLp 2 η with hH
  set Ξ : EuclideanSpace ℂ (P.steps.finA × P.steps.finB) := WithLp.toLp 2 ξ with hΞ
  set Z : EuclideanSpace ℂ (P.steps.finA × P.steps.finB) := WithLp.toLp 2 ζ with hZ
  have hnormE : ∀ v : P.steps.finA × P.steps.finB → ℂ, (star v ⬝ᵥ v).re = 1 →
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (P.steps.finA × P.steps.finB))‖ = 1 := by
    intro v hv
    rw [← vnorm_eq, vnorm, ← re_dot_self, hv, Real.sqrt_one]
  have hHn : ‖H‖ = 1 := hnormE η (by rw [hη, dot_unitary _ (hkU _ _ h1U hUB.1), hunit])
  have hΞn : ‖Ξ‖ = 1 := hnormE ξ (by rw [hξ, dot_unitary _ (hkU _ _ hUA.1 hUB.1), hunit])
  have hZn : ‖Z‖ = 1 := hnormE ζ (by rw [hζ, dot_unitary _ (hkU _ _ hUA.1 h1U'), hunit])
  have hbr : ∀ v w : P.steps.finA × P.steps.finB → ℂ, braket v w =
      inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ (P.steps.finA × P.steps.finB))
        (WithLp.toLp 2 w) := fun v w => braket_eq_inner v w
  have hvn : ∀ v w : P.steps.finA × P.steps.finB → ℂ, vnorm (v - w) =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (P.steps.finA × P.steps.finB)) - WithLp.toLp 2 w‖ := by
    intro v w
    rw [vnorm_eq, WithLp.toLp_sub]
  have hHΞ : ‖inner ℂ H Ξ‖ ≤ 1 - gammaErr ε := by
    rw [← hbr, gammaErr]
    linarith [hkey]
  have hΞH : ‖inner ℂ Ξ H‖ ≤ 1 - gammaErr ε := by
    rw [norm_inner_symm]
    exact hHΞ
  have hHZ : ‖H - Z‖ ≤ 2 * Real.sqrt (6 * P.QIC mu0) := by
    rw [← hvn]
    exact hηζ
  -- `γ > 0`
  have hγ : 0 < gammaErr ε := by
    unfold gammaErr
    have h1 : ε * (1 - ε) < 1 / 4 := by nlinarith
    have h2 : Real.sqrt (ε * (1 - ε)) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by nlinarith) h1
    linarith
  -- the overlap of `ξ` and `ζ`
  have hΞZ : ‖inner ℂ Ξ Z‖ ≤ 1 - gammaErr ε + 2 * Real.sqrt (6 * P.QIC mu0) := by
    have e : inner ℂ Ξ Z = inner ℂ Ξ H + inner ℂ Ξ (Z - H) := by
      rw [inner_sub_right]; ring
    rw [e]
    calc ‖inner ℂ Ξ H + inner ℂ Ξ (Z - H)‖ ≤ ‖inner ℂ Ξ H‖ + ‖inner ℂ Ξ (Z - H)‖ := norm_add_le _ _
      _ ≤ (1 - gammaErr ε) + ‖Ξ‖ * ‖Z - H‖ := add_le_add hΞH (norm_inner_le_norm _ _)
      _ ≤ 1 - gammaErr ε + 2 * Real.sqrt (6 * P.QIC mu0) := by
        rw [hΞn, one_mul, norm_sub_rev]
        linarith
  -- distances
  have hdist : ∀ V W : EuclideanSpace ℂ (P.steps.finA × P.steps.finB), ‖V‖ = 1 → ‖W‖ = 1 →
      ‖V - W‖ ^ 2 = 2 - 2 * (inner ℂ V W).re := by
    intro V W hV hW
    rw [@norm_sub_sq ℂ, hV, hW]
    simp only [RCLike.re_to_complex]
    ring
  have hΞH2 : 2 * gammaErr ε ≤ ‖Ξ - H‖ ^ 2 := by
    rw [hdist Ξ H hΞn hHn]
    have := Complex.re_le_norm (inner ℂ Ξ H)
    linarith
  have hsqrt2 : Real.sqrt (2 * gammaErr ε) ≤ ‖Ξ - H‖ := by
    calc Real.sqrt (2 * gammaErr ε) ≤ Real.sqrt (‖Ξ - H‖ ^ 2) := Real.sqrt_le_sqrt hΞH2
      _ = ‖Ξ - H‖ := Real.sqrt_sq (norm_nonneg _)
  have htri : ‖Ξ - H‖ ≤ ‖Ξ - Z‖ + ‖H - Z‖ := by
    calc ‖Ξ - H‖ ≤ ‖Ξ - Z‖ + ‖Z - H‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖Ξ - Z‖ + ‖H - Z‖ := by rw [norm_sub_rev Z H]
  refine ⟨hγ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gammaErr]; linarith [hkey]
  · rw [hbr]; exact hΞZ
  · rw [hvn]; exact hsqrt2
  · rw [hvn]
    exact max_le (norm_nonneg _) (by linarith)
  · intro hQ
    have hs : 2 * Real.sqrt (6 * P.QIC mu0) ≤ gammaErr ε / 2 := by
      have h6 : 6 * P.QIC mu0 ≤ (gammaErr ε / 4) ^ 2 := by nlinarith
      have := Real.sqrt_le_sqrt h6
      rw [Real.sqrt_sq (by linarith)] at this
      linarith
    have hΞZ' : ‖inner ℂ Ξ Z‖ ≤ 1 - gammaErr ε / 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · exact Complex.re_le_norm _
    · rw [hbr]; exact hΞZ'
    · rw [hvn]
      have h2 : gammaErr ε ≤ ‖Ξ - Z‖ ^ 2 := by
        rw [hdist Ξ Z hΞn hZn]
        have := Complex.re_le_norm (inner ℂ Ξ Z)
        linarith
      calc Real.sqrt (gammaErr ε) ≤ Real.sqrt (‖Ξ - Z‖ ^ 2) := Real.sqrt_le_sqrt h2
        _ = ‖Ξ - Z‖ := Real.sqrt_sq (norm_nonneg _)
