-- Prove2me | Definitions.hex_e0.hex_47.Def_EulerChunk3641_017ha
-- name    : EulerChunk3641_017ha
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:08:17.040732+00:00
-- url     : https://prove2.me/theorems/e047aa63-14ec-5a0a-a3f0-3bc821a16b96
-- title:
--   EulerChunk3641_017ha
-- statement:
--   EulerChunk3641_017ha is a chunk of the Euler equation development, importing only the published server module Def_EulerChunk3641_017gb. It continues the Euler500 sequence with monotone enlargement of the source budgets and common external radius estimates for the mean, forced transverse and nonlinear packet estimates. $$\mathrm{Euler}$$ The unit statements are preserved verbatim from the canonical chunk modulo imports. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017gb (job bf13d839 PUBLISHED run463 2nd poll, tid 9146afb8, server sha 7450113e); all 115 canonical imports stripped (incl trailing trap block); hog grep zero (_path:=rfl/Field.congr absent); maxHeartbeats absent; universe-annotation zero; gate463 own olean-deleted rebuild EXIT0 Built 3.7s wall 5.00s pinned v4.33.1 shared-cache sandbox.

import Definitions.hex_91.hex_46.Def_EulerChunk3641_017gb

section EulerChunkUnit

/-! Monotone enlargement of the actual source budgets and a common external
radius for the mean, forced transverse and nonlinear packet estimates. -/

noncomputable section

namespace EulerMeanPacketProvider.Budget

variable {D : Data} {q : ℕ} {R : ℝ} (M : Budget D q R)

/-- Only the three upper-radius guards change.  Every coefficient, inverse
constant, and actual source solver is preserved. -/
def enlargeRadius (R' : ℝ) (h : R ≤ R') : Budget D q R' where
  toSobolevData := { M.toSobolevData with
    radius_budget := M.radius_budget.trans h
    acceleration_budget := M.acceleration_budget.trans h
    continuous_acceleration_budget := M.continuous_acceleration_budget.trans h }
  forcing_one := M.forcing_one
  forcing_time := M.forcing_time

@[simp] theorem enlargeRadius_velocityCost (R' : ℝ) (h : R ≤ R') :
    (M.enlargeRadius R' h).velocityCost = M.velocityCost := rfl

@[simp] theorem enlargeRadius_derivativeCost (R' : ℝ) (h : R ≤ R') :
    (M.enlargeRadius R' h).derivativeCost = M.derivativeCost := rfl

@[simp] theorem enlargeRadius_pressureGradientCost (R' : ℝ) (h : R ≤ R') :
    (M.enlargeRadius R' h).pressureGradientCost = M.pressureGradientCost := rfl

end EulerMeanPacketProvider.Budget

namespace EulerTransversePacketJoin

open EulerTransversePacketProvider

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}

/-- The homogeneous propagator, time profile and all source constants are
unchanged.  The five external-radius inequalities are monotone. -/
def Budget.enlargeRadius (L : Budget D τ hτ hτT B ι q) (R' : ℝ) (h : L.R ≤ R') :
    Budget D τ hτ hτT B ι q :=
  { L with
    R := R'
    history_weak := L.history_weak.trans h
    history_strong := L.history_strong.trans h
    history_uniform := L.history_uniform.trans h
    forcing_radius := L.forcing_radius.trans h
    forward_radius := L.forward_radius.trans h }

@[simp] theorem Budget.enlargeRadius_R (L : Budget D τ hτ hτT B ι q)
    (R' : ℝ) (h : L.R ≤ R') : (L.enlargeRadius R' h).R = R' := rfl

@[simp] theorem Budget.enlargeRadius_fullProfile (L : Budget D τ hτ hτT B ι q)
    (R' : ℝ) (h : L.R ≤ R') : (L.enlargeRadius R' h).fullProfile = L.fullProfile := rfl

@[simp] theorem Budget.enlargeRadius_commonCost (L : Budget D τ hτ hτT B ι q)
    (R' : ℝ) (h : L.R ≤ R') : (L.enlargeRadius R' h).commonCost = L.commonCost := rfl

/-- The normal inverse radius and the actual inverse-frame/strain jets stay
fixed; only the target radius of their multiplier bound is enlarged. -/
def NormalBudget.enlargeRadius {R : ℝ} (N : NormalBudget D q R) (R' : ℝ) (h : R ≤ R') :
    NormalBudget D q R' := { N with radius := N.radius.trans h }

variable {P : ℝ}
  (L : Budget D τ hτ hτT B (Fin 4) q) (N : NormalBudget D q L.R)

@[simp] theorem Budget.enlargeRadius_pressureAmplitude (R' : ℝ) (h : L.R ≤ R') :
    (L.enlargeRadius R' h).pressureAmplitude (P := P) (N.enlargeRadius R' h) =
      L.pressureAmplitude (P := P) N := rfl

@[simp] theorem Budget.enlargeRadius_correctorAmplitude (R' : ℝ) (h : L.R ≤ R') :
    (L.enlargeRadius R' h).correctorAmplitude (P := P) (N.enlargeRadius R' h) =
      L.correctorAmplitude (P := P) N := rfl

@[simp] theorem Budget.enlargeRadius_correctorTimeAmplitude (R' : ℝ) (h : L.R ≤ R') :
    (L.enlargeRadius R' h).correctorTimeAmplitude (P := P) (N.enlargeRadius R' h) =
      L.correctorTimeAmplitude (P := P) N := rfl

end EulerTransversePacketJoin

namespace EulerMeanPacketProvider.Budget.GradeGuards

variable {D : Data} {R : ℝ} {M : Budget D 6 R}

theorem enlargeRadius (W : GradeGuards M) (R' : ℝ) (h : R ≤ R') :
    GradeGuards (M.enlargeRadius R' h) :=
  ⟨W.velocity.trans h,W.derivative.trans h,W.pressureGradient.trans h⟩

end EulerMeanPacketProvider.Budget.GradeGuards

namespace EulerTransversePacketJoin.Budget.GradeGuards

open EulerTransversePacketProvider

variable {P : ℝ}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  {L : Budget D τ hτ hτT B (Fin 4) 6} {N : NormalBudget D 6 L.R}

theorem enlargeRadius (W : GradeGuards (P := P) L N) (R' : ℝ) (h : L.R ≤ R') :
    GradeGuards (P := P) (L.enlargeRadius R' h) (N.enlargeRadius R' h) :=
  ⟨W.common.trans h,W.corrector.trans h,W.correctorTime.trans h,W.pressureGradient.trans h⟩

end EulerTransversePacketJoin.Budget.GradeGuards

namespace EulerPacketCylinderField.Field

open EulerPacketProfileRecursion EulerGevrey EulerOperatorGevreyCalculus

theorem WordBound.mono_radius {P T : ℝ} [Fact (0 < P)]
    {raw : VectorField} {G : Field P T raw} {q d : ℕ} {R R' A : ℝ}
    (hG : G.WordBound q R A d) (hR : 0 ≤ R) (hA : 0 ≤ A) (h : R ≤ R') :
    G.WordBound q R' A d := fun n => (hG n).trans
      (mul_le_mul_of_nonneg_left (majorant_radius_mono R R' hR h d n) hA)

end EulerPacketCylinderField.Field

namespace EulerPacketCommonRadius

open EulerPacketCylinderField EulerPacketProfileRecursion EulerParameterWordGevrey

variable {P Tc : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P Tc O}
  {DM : EulerMeanPacketProvider.Data} {Rm : ℝ} (M : EulerMeanPacketProvider.Budget DM 6 Rm)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : EulerTransversePacketProvider.Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le)}
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (N : EulerTransversePacketJoin.NormalBudget D 6 L.R) (CB : CoefficientBudget C)

/-- Every summand is a fixed source quantity.  There is no occurrence of the
new target radius, the forcing amplitude, or the recursive grade on the right. -/
def commonRadius : ℝ :=
  Rm + L.R + CB.termCost + sobolevCoefficientRadius (Fin 4) CB.Rc +
    M.velocityCost + M.derivativeCost + M.pressureGradientCost +
      L.commonCost + L.correctorAmplitude (P := P) N +
        L.correctorTimeAmplitude (P := P) N + 3*L.pressureAmplitude (P := P) N

theorem commonRadius_bounds :
    Rm ≤ commonRadius M L N CB ∧
    L.R ≤ commonRadius M L N CB ∧
    CB.termCost ≤ commonRadius M L N CB ∧
    sobolevCoefficientRadius (Fin 4) CB.Rc ≤ commonRadius M L N CB ∧
    M.velocityCost ≤ commonRadius M L N CB ∧
    M.derivativeCost ≤ commonRadius M L N CB ∧
    M.pressureGradientCost ≤ commonRadius M L N CB ∧
    L.commonCost ≤ commonRadius M L N CB ∧
    L.correctorAmplitude (P := P) N ≤ commonRadius M L N CB ∧
    L.correctorTimeAmplitude (P := P) N ≤ commonRadius M L N CB ∧
    3*L.pressureAmplitude (P := P) N ≤ commonRadius M L N CB := by
  have hm : 0 ≤ Rm := zero_le_one.trans M.radius_bounds.1
  have hl : 0 ≤ L.R := zero_le_one.trans L.radius_bounds.1
  have hc := CB.termCost_nonneg
  have hrc := sobolevCoefficientRadius_nonneg (ι := Fin 4) CB.Rc CB.Rc_nonneg
  have hmv := M.costs_nonneg.1
  have hmt := M.costs_nonneg.2.1
  have hmp := M.costs_nonneg.2.2.2
  have hlv := L.commonCost_nonneg
  have hlc := L.correctorAmplitude_nonneg (P := P) N
  have hlct := L.correctorTimeAmplitude_nonneg (P := P) N
  have hlp := L.pressureAmplitude_nonneg (P := P) N
  dsimp only [commonRadius]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Every target radius at least this fixed threshold allows the actual
enlarged budgets, with their original source constants and time profile. -/
theorem commonRadius_guards (R' : ℝ) (h : commonRadius M L N CB ≤ R') :
    ∃ (hM : Rm ≤ R') (hL : L.R ≤ R'),
      EulerMeanPacketProvider.Budget.GradeGuards (M.enlargeRadius R' hM) ∧
      EulerTransversePacketJoin.Budget.GradeGuards (P := P)
        (L.enlargeRadius R' hL) (N.enlargeRadius R' hL) ∧
      CB.termCost ≤ R' ∧ sobolevCoefficientRadius (Fin 4) CB.Rc ≤ R' := by
  obtain ⟨hm,hl,hc,hrc,hmv,hmt,hmp,hlv,hlc,hlct,hlp⟩ := commonRadius_bounds M L N CB
  refine ⟨hm.trans h,hl.trans h,?_,?_,hc.trans h,hrc.trans h⟩
  · exact ⟨hmv.trans h,hmt.trans h,hmp.trans h⟩
  · exact ⟨hlv.trans h,hlc.trans h,hlct.trans h,hlp.trans h⟩

/-- Concrete source-preserving rebudgeting at one common radius closes all
linear grade guards and the nonlinear coefficient/finite-sum guards. -/
theorem exists_common_radius :
    ∃ (R' : ℝ) (hM : Rm ≤ R') (hL : L.R ≤ R'),
      EulerMeanPacketProvider.Budget.GradeGuards (M.enlargeRadius R' hM) ∧
      EulerTransversePacketJoin.Budget.GradeGuards (P := P)
        (L.enlargeRadius R' hL) (N.enlargeRadius R' hL) ∧
      CB.termCost ≤ R' ∧ sobolevCoefficientRadius (Fin 4) CB.Rc ≤ R' :=
  ⟨commonRadius M L N CB,commonRadius_guards M L N CB _ le_rfl⟩

end EulerPacketCommonRadius
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The additional primary guards can be met by one explicit enlargement of
the common external radius. Neither source coefficients nor profile costs
are changed. The extra lower bound can include the actual terminal-wave
radius, before the recursive solve begins.
-/

noncomputable section

namespace EulerTransversePacketPrimary

open EulerTransversePacketProvider EulerParameterWordGevrey EulerTransverseFixedSobolev
  EulerTimeLpGramSobolev EulerTimeLpAccelerationSobolev EulerFixedEvolutionSobolev
  EulerCylinderDirichlet.Coefficients EulerSourceCylinderForwardSobolev EulerLinearDuhamel

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B ι q)

def weakRadius : ℝ :=
  2*blockCost ι q τ L.Rc L.C₀ L.C₁ L.CH (D.initial τ hτ hτT.le).frameLower
    (endpointForcingCost ι q τ L.Rc L.C₁)*(sobolevCoefficientRadius ι L.Rc+1)

def strongRadius : ℝ :=
  2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower L.Rc L.C₀
    (accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁ (endpointForcingCost ι q τ L.Rc L.C₁) 1)*
      (sobolevCoefficientRadius ι L.Rc+1)

def uniformRadius : ℝ :=
  2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower L.Rc L.C₀
    (accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁ (endpointForcingCost ι q τ L.Rc L.C₁) (traceCost τ))*
      (sobolevCoefficientRadius ι L.Rc+1)

def forwardRadius : ℝ :=
  2*forwardSobolevCost ι q (D.T-τ) L.C (τ⁻¹+traceCost τ)
    (forcingCost ι q L.Ri L.C₀*0) (18*L.Ri*L.C₀*L.C₁) (4*L.Ri)*
      (sobolevCoefficientRadius ι (4*L.Ri)+1)

def requiredRadius (extra : ℝ) : ℝ :=
  max extra (max L.R (max (weakRadius L) (max (strongRadius L) (max (uniformRadius L) (forwardRadius L)))))

theorem le_requiredRadius (extra : ℝ) : L.R ≤ requiredRadius L extra :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem extra_le_requiredRadius (extra : ℝ) : extra ≤ requiredRadius L extra := le_max_left _ _

def enlargeForPrimary (extra : ℝ) : EulerTransversePacketJoin.Budget D τ hτ hτT B ι q :=
  L.enlargeRadius (requiredRadius L extra) (le_requiredRadius L extra)

theorem requiredBudget (extra : ℝ) : Budget (enlargeForPrimary L extra) := {
  history_weak := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  history_strong := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  history_uniform := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  forward_radius := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) }

namespace Budget

variable {L} (H : Budget L) (R' : ℝ) (hR : L.R ≤ R')

include H in
theorem enlargeRadius : Budget (L.enlargeRadius R' hR) := {
  history_weak := H.history_weak.trans hR
  history_strong := H.history_strong.trans hR
  history_uniform := H.history_uniform.trans hR
  forward_radius := H.forward_radius.trans hR }

@[simp] theorem enlargeRadius_velocityCost : (H.enlargeRadius R' hR).velocityCost = H.velocityCost := rfl

@[simp] theorem enlargeRadius_derivativeCost : (H.enlargeRadius R' hR).derivativeCost = H.derivativeCost := rfl

end Budget
end EulerTransversePacketPrimary
end
end EulerChunkUnit

section EulerChunkUnit

/-! The primary grade imposes only finitely many fixed lower bounds on the
external radius.  Enlarging it leaves the time profile and every source cost
unchanged, including the terminal amplitude before its scalar multiplier. -/

noncomputable section

namespace EulerTransversePacketPrimary.Budget

open EulerTransversePacketProvider

variable {P : ℝ}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  {L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6}
  (H : Budget L) (N : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (C : ℝ)

def gradeRadius : ℝ :=
  max L.R (max (H.commonCost*C) (max (H.correctorAmplitude (P := P) N*C)
    (max (H.correctorTimeAmplitude (P := P) N*C) (3*H.pressureAmplitude (P := P) N*C))))

theorem gradeRadius_bounds :
    L.R ≤ H.gradeRadius (P := P) N C ∧
    H.commonCost*C ≤ H.gradeRadius (P := P) N C ∧
    H.correctorAmplitude (P := P) N*C ≤ H.gradeRadius (P := P) N C ∧
    H.correctorTimeAmplitude (P := P) N*C ≤ H.gradeRadius (P := P) N C ∧
    3*H.pressureAmplitude (P := P) N*C ≤ H.gradeRadius (P := P) N C := by
  unfold gradeRadius
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))⟩

theorem gradeRadius_guards (hC : 0 ≤ C) (R' : ℝ)
    (hR : H.gradeRadius (P := P) N C ≤ R') :
    ∃ h : L.R ≤ R', GradeGuards (P := P) (H.enlargeRadius R' h)
      (N.enlargeRadius R' h) C := by
  have hb := H.gradeRadius_bounds (P := P) N C
  refine ⟨hb.1.trans hR, ?_⟩
  exact ⟨hC, hb.2.1.trans hR, hb.2.2.1.trans hR,
    hb.2.2.2.1.trans hR, hb.2.2.2.2.trans hR⟩

/-- An arbitrary extra requirement can be included without changing any
source cost or the primary time profile. -/
theorem exists_grade_radius (hC : 0 ≤ C) (extra : ℝ) :
    ∃ R' : ℝ, extra ≤ R' ∧ ∃ h : L.R ≤ R',
      GradeGuards (P := P) (H.enlargeRadius R' h) (N.enlargeRadius R' h) C :=
  ⟨max extra (H.gradeRadius (P := P) N C), le_max_left _ _,
    H.gradeRadius_guards N C hC _ (le_max_right _ _)⟩

namespace GradeGuards

variable {H N C}

theorem enlargeRadius (W : GradeGuards (P := P) H N C) (R' : ℝ) (h : L.R ≤ R') :
    GradeGuards (P := P) (H.enlargeRadius R' h) (N.enlargeRadius R' h) C :=
  ⟨W.terminal_nonneg, W.common.trans h, W.corrector.trans h,
    W.correctorTime.trans h, W.pressureGradient.trans h⟩

end GradeGuards
end EulerTransversePacketPrimary.Budget
end
end EulerChunkUnit

section EulerChunkUnit

/-! One source-dependent radius accommodates the literal terminal wave, the
primary endpoint solve, all later linear solves, and every recursive grade. -/

noncomputable section

namespace EulerPacketTerminalDatum

open EulerPacketCylinderField EulerPacketProfileRecursion EulerParameterWordGevrey

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : EulerTransversePacketProvider.Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le)}
  {M : EulerMeanPacketProvider.Data} {Rm Tc : ℝ} {O : Operators}
  {C : CoefficientData period Tc O}
  (LM : EulerMeanPacketProvider.Budget M 6 Rm)
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (BC : CoefficientBudget C) (δ : ℝ) (ξ : U)

include LM NB

/-- The terminal amplitude and the recursive grade do not enter this radius
choice.  The original time profile is preserved exactly. -/
theorem exists_initialized_budgets :
    ∃ (L' : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
      (H' : EulerTransversePacketPrimary.Budget L')
      (N' : EulerTransversePacketJoin.NormalBudget D 6 L'.R)
      (M' : EulerMeanPacketProvider.Budget M 6 L'.R),
      L'.fullProfile = L.fullProfile ∧
      EulerTransversePacketJoin.Budget.GradeGuards (P := period) L' N' ∧
      EulerMeanPacketProvider.Budget.GradeGuards M' ∧
      EulerTransversePacketPrimary.Budget.GradeGuards (P := period) H' N'
        (wordCost (Fin 4) 6 δ*‖ξ‖) ∧
      wordRadius (Fin 4) δ ≤ L'.R ∧ BC.termCost ≤ L'.R ∧
      sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L'.R := by
  let Lp := EulerTransversePacketPrimary.enlargeForPrimary L (wordRadius (Fin 4) δ)
  have hLp : L.R ≤ Lp.R := EulerTransversePacketPrimary.le_requiredRadius L _
  let Np := NB.enlargeRadius Lp.R hLp
  let Hp := EulerTransversePacketPrimary.requiredBudget L (wordRadius (Fin 4) δ)
  let terminalCost := wordCost (Fin 4) 6 δ*‖ξ‖
  have ht : 0 ≤ terminalCost := mul_nonneg (wordCost_nonneg 6 δ) (norm_nonneg ξ)
  let R' := max (EulerPacketCommonRadius.commonRadius LM Lp Np BC)
    (Hp.gradeRadius (P := period) Np terminalCost)
  obtain ⟨hm,hl,wm,wl,hc,hrc⟩ :=
    EulerPacketCommonRadius.commonRadius_guards LM Lp Np BC R' (le_max_left _ _)
  obtain ⟨hl',wp⟩ := Hp.gradeRadius_guards Np terminalCost ht R' (le_max_right _ _)
  refine ⟨Lp.enlargeRadius R' hl, Hp.enlargeRadius R' hl,
    Np.enlargeRadius R' hl, LM.enlargeRadius R' hm, rfl, wl, wm, ?_, ?_, hc, hrc⟩
  · exact wp
  · exact (EulerTransversePacketPrimary.extra_le_requiredRadius L (wordRadius (Fin 4) δ)).trans hl

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! The nonlinear packet coefficient budget follows from the original spatial
jets of the inverse deformation and strain.  The transported unit normal uses
the same radius and amplitude. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerMeanCoefficients EulerPacketPointJets
  EulerPacketProfileRecursion EulerGevrey EulerTransverseBoundedFrame
open scoped ContDiff BoundedContinuousFunction

theorem MatrixCoefficient.path_eq_of_raw_eq {T : ℝ}
    {raw raw' : Domain → Space →L[ℝ] Space}
    (G : MatrixCoefficient T raw) (H : MatrixCoefficient T raw')
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = raw' (t,(x,θ))) :
    G.path = H.path := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  exact (G.raw_eq t x 0).symm.trans ((he t x 0).trans (H.raw_eq t x 0))

theorem VectorCoefficient.path_eq_of_raw_eq {T : ℝ} {raw raw' : VectorField}
    (G : VectorCoefficient T raw) (H : VectorCoefficient T raw')
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = raw' (t,(x,θ))) :
    G.path = H.path := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  exact (G.raw_eq t x 0).symm.trans ((he t x 0).trans (H.raw_eq t x 0))

/-- Changing the solver fields of the packet operators does not change the
coefficient budget when the three actual coefficients agree on the interval. -/
def CoefficientBudget.of_raw_eq {P T : ℝ} {O O' : Operators}
    {G : CoefficientData P T O} (B : CoefficientBudget G)
    (H : CoefficientData P T O')
    (hi : ∀ (t : Icc (0 : ℝ) T) x θ,
      O.inverseFrame (t,(x,θ)) = O'.inverseFrame (t,(x,θ)))
    (hs : ∀ (t : Icc (0 : ℝ) T) x θ,
      O.strain (t,(x,θ)) = O'.strain (t,(x,θ)))
    (hn : ∀ (t : Icc (0 : ℝ) T) x θ,
      O.normal (t,(x,θ)) = O'.normal (t,(x,θ))) : CoefficientBudget H where
  Rc := B.Rc
  amplitude := B.amplitude
  Rc_nonneg := B.Rc_nonneg
  amplitude_nonneg := B.amplitude_nonneg
  inverse_bound n a := by
    rw [← G.inverse.path_eq_of_raw_eq H.inverse hi]
    exact B.inverse_bound n a
  strain_bound n a := by
    rw [← G.strain.path_eq_of_raw_eq H.strain hs]
    exact B.strain_bound n a
  normal_bound n a := by
    rw [← G.normal.path_eq_of_raw_eq H.normal hn]
    exact B.normal_bound n a

theorem MatrixCoefficient.changeTime_translation_bound {T T' : ℝ}
    {raw : Domain → Space →L[ℝ] Space} (G : MatrixCoefficient T raw)
    (h : T = T') (n : ℕ) (a : Space) (C : ℝ)
    (hb : ‖iteratedFDeriv ℝ n (translateCoefficientPath G.path) a‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (G.changeTime h).path) a‖ ≤ C := by
  subst T'
  exact hb

theorem VectorCoefficient.changeTime_translation_bound {T T' : ℝ}
    {raw : VectorField} (G : VectorCoefficient T raw)
    (h : T = T') (n : ℕ) (a : Space) (C : ℝ)
    (hb : ‖iteratedFDeriv ℝ n (translateCoefficientPath G.path) a‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (G.changeTime h).path) a‖ ≤ C := by
  subst T'
  exact hb

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U)
  (I : EulerTransversePacketProvider.InitialData P D) (hT : M.T = D.T)

/-- Uniform compact-time translation bounds for the literal source coefficients.
Only the original inverse-frame and strain jets are inputs; in particular the
normal has no independent bound and there is no loss in radius or amplitude. -/
def sourceCoefficientBudget (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hI : ∀ n t x,
      ‖iteratedFDeriv ℝ n (D.FInv.field t : Space → Space →L[ℝ] Space) x‖ ≤
        C*majorant Rc 0 n)
    (hM : ∀ n t x,
      ‖iteratedFDeriv ℝ n (D.M.field t : Space → Space →L[ℝ] Space) x‖ ≤
        C*majorant Rc 0 n) : CoefficientBudget (sourceCoefficientData P M D I hT) where
  Rc := Rc
  amplitude := C
  Rc_nonneg := hRc
  amplitude_nonneg := hC
  inverse_bound n a := by
    apply MatrixCoefficient.changeTime_translation_bound
    exact D.FInv.norm_iteratedFDeriv_translation_le n (C*majorant Rc 0 n)
      (mul_nonneg hC (majorant_nonneg Rc hRc 0 n)) (hI n) a
  strain_bound n a := by
    apply MatrixCoefficient.changeTime_translation_bound
    exact D.M.norm_iteratedFDeriv_translation_le n (C*majorant Rc 0 n)
      (mul_nonneg hC (majorant_nonneg Rc hRc 0 n)) (hM n) a
  normal_bound n a := by
    apply VectorCoefficient.changeTime_translation_bound
    exact D.normal.norm_iteratedFDeriv_translation_le n (C*majorant Rc 0 n)
      (mul_nonneg hC (majorant_nonneg Rc hRc 0 n))
      (fun t x => normalCoefficient_derivative_bound D.m₀ D.FInv D.m₀_unit n
        (C*majorant Rc 0 n) (hI n) t x) a

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Both nonlinear-profile and exact-correction coefficient budgets are
derived from the original joined-source coefficient bounds. -/

noncomputable section

namespace EulerPacketCylinderField

open EulerTransversePacketProvider

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))

def joinedCoefficientBudget {R : ℝ} (NB : EulerTransversePacketJoin.NormalBudget D 6 R) :
    CoefficientBudget (joinedSourceCoefficientData P M D τ hτ hτT B hTime) :=
  (sourceCoefficientBudget P M D (InitialData.zero P D) hTime NB.Rc NB.C
    NB.Rc_nonneg NB.C_nonneg NB.inverse_bound NB.strain_bound).of_raw_eq
    (joinedSourceCoefficientData P M D τ hτ hτT B hTime)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end EulerPacketCylinderField

namespace EulerTransversePacketJoin.Budget

open EulerTransversePacketProvider EulerPacketCorrectionCoefficients
  EulerOperatorGevreyCalculus EulerGevrey

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  (L : Budget D τ hτ hτT B (Fin 4) 6) (NB : NormalBudget D 6 L.R)

/-- No additional coefficient-bound hypothesis is needed by correction:
the source frame, frame derivative and inverse bounds already suffice. -/
def correctionCoefficients (P : ℝ) [Fact (0 < P)] : CorrectionCoefficientBudget D P :=
  correctionCoefficientBudget D P (max L.Rc NB.Rc) L.C₀ L.C₁ NB.C
    (L.Rc_nonneg.trans (le_max_left _ _)) L.C₀_nonneg L.C₁_nonneg NB.C_nonneg
    (fun n t x => (L.frame_bound n t x).trans
      (mul_le_mul_of_nonneg_left
        (majorant_radius_mono L.Rc (max L.Rc NB.Rc) L.Rc_nonneg (le_max_left _ _) 0 n) L.C₀_nonneg))
    (fun n t x => (L.frameDerivative_bound n t x).trans
      (mul_le_mul_of_nonneg_left
        (majorant_radius_mono L.Rc (max L.Rc NB.Rc) L.Rc_nonneg (le_max_left _ _) 0 n) L.C₁_nonneg))
    (fun n t x => (NB.inverse_bound n t x).trans
      (mul_le_mul_of_nonneg_left
        (majorant_radius_mono NB.Rc (max L.Rc NB.Rc) NB.Rc_nonneg (le_max_right _ _) 0 n) NB.C_nonneg))

end EulerTransversePacketJoin.Budget
end
end EulerChunkUnit


