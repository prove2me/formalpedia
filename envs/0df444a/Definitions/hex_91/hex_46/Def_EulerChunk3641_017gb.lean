-- Prove2me | Definitions.hex_91.hex_46.Def_EulerChunk3641_017gb
-- name    : EulerChunk3641_017gb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:04:37.671121+00:00
-- url     : https://prove2.me/theorems/9146afb8-6c0f-52d1-af08-7a15db5215b0
-- title:
--   EulerChunk3641_017gb
-- statement:
--   EulerChunk3641_017gb is a chunk of the Euler equation development, importing only the published server module Def_EulerChunk3641_017ga. It continues coefficient-path and packet field estimates in the Euler500 sequence. $$\mathrm{Euler}$$ The unit statements are preserved verbatim from the canonical chunk modulo imports. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017ga (job 2b2fbae0 PUBLISHED run461, tid 5aa31308, server sha 8513ebce); all 113 canonical imports stripped; hog grep zero; maxHeartbeats absent; universe-annotation zero.

import Definitions.hex_5a.hex_a3.Def_EulerChunk3641_017ga

section EulerChunkUnit

/-! The exact nonlinear energy constant is a fixed source quantity,
independent of the Sobolev order, truncation and oscillation frequency. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open EulerPacketCylinderField EulerAllOrderCorrectionData EulerCorrectionEnergyData
  EulerNonlinearEnergyConstants EulerGevreyGrowthCoefficient EulerGevreyMetricEstimate
  EulerGevreyRestriction EulerLiftedGradientSpace EulerCylinderSobolevSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]
  (Kc : CorrectionCoefficientBudget D P)

def growthCoefficient (B0 B1 : ℝ) : ℝ :=
  let c := D.inverseBound⁻¹
  let first := inverseMetricFirstBound D
  energyConstant P
    (growthBudgetBase c (inverseMetricTimeBound D) first+
      growthBudgetSlope c first*sobolevEmbeddingConstant P 6*B0)
    (growthBudgetSlope c first*sobolevEmbeddingConstant P 6*metricAmplification c)
    (inverseMetricBound D/c) Kc.B Kc.M B0 B1 Kc.A0 Kc.A2 c

theorem growthCoefficient_eq (B0 B1 κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (q : ℕ) :
    growthCoefficient D P Kc B0 B1 =
      energyConstant P ((sourceMetricBudget D P κ hκ Z G q).growth0 P B0)
        ((sourceMetricBudget D P κ hκ Z G q).growth1 P)
        ((sourceMetricBudget D P κ hκ Z G q).multiplier P)
        Kc.B Kc.M B0 B1 Kc.A0 Kc.A2 (sourceMetricBudget D P κ hκ Z G q).c := rfl

theorem growthCoefficient_pos (B0 B1 : ℝ) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) :
    0 < growthCoefficient D P Kc B0 B1 := by
  let Z := (Field.zero P D.T).toFieldTower
  let K := sourceMetricBudget D P 0 (by norm_num) Z Z 0
  obtain ⟨h0,h1,hk⟩ := K.constants_nonneg P B0 hB0
  rw [growthCoefficient_eq D P Kc B0 B1 0 (by norm_num) Z Z 0]
  exact energyConstant_pos P _ _ _ _ _ _ _ _ _ _ h0 h1 hk Kc.B_nonneg
    (zero_le_one.trans Kc.M_one_le) hB0 hB1 Kc.A0_nonneg Kc.A2_nonneg K.c_pos

end EulerPacketCorrectionCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual finite-order correction budgets for the initialized packet.
All coefficient and field bounds are supplied by the checked constructions. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerParameterWordGevrey EulerPacketCoarseMajorant EulerPacketCorrectionConstants
  EulerPacketCorrectionCoefficients EulerCorrectionEnergyData EulerCorrectionEnergyMajorants

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (Cagree : SourceCoefficientAgreement M D)
  (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)

def initializedMetricBudget (q : ℕ) :
    MetricBudget period D.T D.T_pos.le
      ((initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).atOrder period (q+1)) :=
  sourceMetricBudgetOfFields D period k⁻¹
    (by rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < k))]
        exact inv_le_one_of_one_le₀ (by linarith))
    (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k)
    (initializedNormalizedResidualField M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk) q

variable
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (H : EulerTransversePacketPrimary.Budget L)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (W : EulerTransversePacketJoin.Budget.GradeGuards (P := period) L NB)
  (LM : EulerMeanPacketProvider.Budget M 6 L.R)
  (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (joinedSourceCoefficientData period M D τ hτ hτT B hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
  (hδ1 : δ ≤ 1) (hα : 0 < α) (hR : wordRadius (Fin 4) δ ≤ L.R)
  (WP : EulerTransversePacketPrimary.Budget.GradeGuards (P := period) H NB (wordCost (Fin 4) 6 δ*‖ξ‖))
  (S : Scales (Icc (0 : ℝ) M.T))
  (hgrowth : timeProfileChange S.growth hTime=α • L.fullProfile)
  (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ))
  (X : ℝ) (hcoef : BC.multiplierCost ≤ k^(1/100 : ℝ)) (hX : 6 ≤ X) (hNX : X-1 ≤ (N : ℝ))
  (Kc : CorrectionCoefficientBudget D period)
  (ρ : C(Icc (0 : ℝ) D.T,ℝ)) (hρ : ∀ t, 0 < ρ t)
  (hpacket : ∀ t, ρ t*(4*L.R) ≤ 1/2)
  (hpressure : ∀ t, 4*Kc.M*(ρ t*Kc.Rc) ≤ 1)

/-- All four field estimates and all coefficient estimates are actual
properties of the initialized source data at this finite Sobolev order. -/
def initializedSpatialBudget (q : ℕ) (hq : 6 ≤ q) :
    SpatialBudget period (by omega : 6 ≤ (q+1)+1)
      ((initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).atOrder period ((q+1)+1))
      (q-4) ρ where
  Rc := Kc.Rc
  M := Kc.M
  B := Kc.B
  B0 := 2*velocity L.R S.H0 BC.multiplierCost
  B1 := 12*velocity L.R S.H0 BC.multiplierCost*(4*L.R)
  A0 := Kc.A0
  A2 := Kc.A2
  residual := 2*Real.exp (-(7/10)*X*Real.log k)
  Rc_nonneg := Kc.Rc_nonneg
  M_one_le := Kc.M_one_le
  B_nonneg := Kc.B_nonneg
  B0_nonneg := mul_nonneg (by norm_num)
    (velocity_nonneg L.R S.H0 BC.multiplierCost (zero_le_one.trans L.radius_bounds.1) BC.multiplierCost_nonneg)
  B1_nonneg := mul_nonneg (mul_nonneg (by norm_num)
    (velocity_nonneg L.R S.H0 BC.multiplierCost (zero_le_one.trans L.radius_bounds.1) BC.multiplierCost_nonneg))
    (mul_nonneg (by norm_num) (zero_le_one.trans L.radius_bounds.1))
  A0_nonneg := Kc.A0_nonneg
  A2_nonneg := Kc.A2_nonneg
  residual_pos := mul_pos (by norm_num) (Real.exp_pos _)
  radius_pos := hρ
  inverse_five t := Kc.inverse_five ((q+1)+1) (by omega) t
  inverse_six t := Kc.inverse_six ((q+1)+1) (by omega) t
  radius_small := hpressure
  metric_derivatives t l hl _ := Kc.metric_derivatives ((q+1)+1) t l hl
  metric_base t r hr := Kc.metric_base ((q+1)+1) t r hr
  background t := initializedCorrection_background M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth Cagree N hN k hk hbase
    (((q+1)+1)+1) (q-4) (by omega) (ρ t) (hρ t) (hpacket t) t
  background_derivative t := initializedCorrection_background_derivative M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth Cagree N hN k hk hbase
    ((q+1)+1) (q-4) (by omega) (ρ t) (hρ t) (hpacket t) t
  linear t := Kc.linear ((q+1)+1) (q-4) (ρ t) (hρ t) (hpressure t) t
  quadratic t := Kc.quadratic k⁻¹
    (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).scale_bound
    ((q+1)+1) (q-4) (ρ t) (hρ t) (hpressure t) t
  residual_bound t := initializedCorrection_residual M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth Cagree N hN k hk hbase
    X hcoef hX hNX ((q+1)+1) (q-4) (by omega) (ρ t) (hρ t) (hpacket t) t

/-- The small drift envelope is kept separate from the full background. -/
def initializedDriftBudget (q : ℕ) (hq : 6 ≤ q) :
    EulerDriftCorrectionBudget.Budget period (by omega : 6 ≤ (q+1)+1)
      ((initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).atOrder period ((q+1)+1))
      (q-4) ρ where
  full := initializedSpatialBudget M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth hbase X hcoef hX hNX Kc ρ hρ hpacket hpressure q hq
  drift := drift L.R S.H0 BC.multiplierCost/k
  drift_nonneg := div_nonneg
    (drift_nonneg L.R S.H0 BC.multiplierCost (zero_le_one.trans L.radius_bounds.1) BC.multiplierCost_nonneg)
    (by linarith)
  drift_bound t := initializedCorrection_drift M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth Cagree N hN k hk hbase
    (((q+1)+1)+1) (q-4) (by omega) (ρ t) (hρ t) (hpacket t) t

theorem initializedDriftBudget_growth (q : ℕ) (hq : 6 ≤ q) :
    combinedConstant period
      (initializedDriftBudget M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk
        L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth hbase X hcoef hX hNX Kc ρ hρ hpacket hpressure q hq).full
      ((initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).metricBudget period D.T_pos.le
        (initializedMetricBudget M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk 0) (q+1)) =
      growthCoefficient D period Kc (2*velocity L.R S.H0 BC.multiplierCost)
        (12*velocity L.R S.H0 BC.multiplierCost*(4*L.R)) := rfl

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! The initialized approximation satisfies the actual lifted divergence
constraint whenever the source deformation is a volume-preserving Jacobian. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerLiftedGradientSpace
open scoped ContDiff

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (Cagree : SourceCoefficientAgreement M D)

include Cagree

theorem initializedPacketField_mem (N : ℕ) (κ : ℝ) (t : Icc (0 : ℝ) M.T)
    (Ξ : Space → Space) (hΞ : ContDiff ℝ ∞ Ξ)
    (hF : ∀ x, fderiv ℝ Ξ x = D.F.field (sourceTime M D hTime t) x)
    (hdet : ∀ x, (EulerPacketPiola.operatorMatrix (D.F.field (sourceTime M D hTime t) x)).det=1) :
    (initializedPacketField M D hTime τ hτ hτT B δ hδ ξ hs α N κ).path t ∈
      divergenceFreeSpace period κ D.m₀ :=
  joinedPacketPullbackField_mem period M D hTime τ hτ hτT B
    (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    rfl rfl
    (fun t x => EulerTransversePacketPrimary.vector_mean_zero τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs) t.val x)
    (joinedTerminalPrimary_tangent period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    Cagree N κ t Ξ hΞ hF hdet

theorem initializedCorrectionData_divergence (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (Ξ : Icc (0 : ℝ) D.T → Space → Space) (hΞ : ∀ t, ContDiff ℝ ∞ (Ξ t))
    (hF : ∀ t x, fderiv ℝ (Ξ t) x = D.F.field t x)
    (hdet : ∀ t x, (EulerPacketPiola.operatorMatrix (D.F.field t x)).det=1)
    (t : Icc (0 : ℝ) D.T) :
    (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk).approximation.field t ∈
      divergenceFreeSpace period k⁻¹ D.m₀ := by
  let tm : Icc (0 : ℝ) M.T := ⟨t.val,by simpa only [hTime] using t.property⟩
  let G := initializedPacketField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹
  have hm : G.path tm ∈ divergenceFreeSpace period k⁻¹ D.m₀ :=
    initializedPacketField_mem M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N k⁻¹ tm
      (Ξ t) (hΞ t) (hF t) (hdet t)
  change ((G.smul k).changeTime hTime).path t ∈ divergenceFreeSpace period k⁻¹ D.m₀
  rw [(G.smul k).changeTime_apply hTime tm]
  exact (divergenceFreeSpace period k⁻¹ D.m₀).smul_mem k hm

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! Explicit scalar choices for the actual drift-aware correction budget.
The error target is exp(-sqrt X), with X=k^ϑ in the source construction. -/

noncomputable section

namespace EulerPacketCorrectionScalar

open Set

def delta (X : ℝ) : ℝ := Real.exp (-Real.sqrt X)

def residual (k X : ℝ) : ℝ := 2*Real.exp (-(7/10)*X*Real.log k)

def initialRadius (R M Rc : ℝ) : ℝ := 1/(1+8*R+4*M*Rc+Rc)

theorem delta_pos (X : ℝ) : 0 < delta X := Real.exp_pos _

theorem delta_le_one (X : ℝ) : delta X ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg X))

theorem residual_pos (k X : ℝ) : 0 < residual k X :=
  mul_pos (by norm_num) (Real.exp_pos _)

/-- One polynomial inverse radius meets both packet-series and pressure-
inverse absorption requirements. -/
theorem initialRadius_bounds (R M Rc : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hRc : 0 ≤ Rc) :
    0 < initialRadius R M Rc ∧ initialRadius R M Rc*(4*R) ≤ 1/2 ∧
      4*M*(initialRadius R M Rc*Rc) ≤ 1 ∧ initialRadius R M Rc*Rc ≤ 1 := by
  have hd : 0 < 1+8*R+4*M*Rc+Rc := by positivity
  have hmc : 0 ≤ M*Rc := mul_nonneg hM hRc
  unfold initialRadius
  refine ⟨one_div_pos.mpr hd, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hd]
    nlinarith
  · rw [show 4*M*(1/(1+8*R+4*M*Rc+Rc)*Rc) =
        (4*M*Rc)/(1+8*R+4*M*Rc+Rc) by ring, div_le_iff₀ hd]
    nlinarith
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hd]
    nlinarith

/-- The actual residual envelope wins over the Gronwall factor with an
explicit linear bound on the source growth cost. -/
theorem residual_small (C T k X : ℝ) (hX : 64 ≤ X) (hk : 1 ≤ Real.log k)
    (hgrowth : 3*C*T ≤ X/4) :
    2*residual k X*Real.exp (3*C*T) ≤ delta X/2 := by
  have hX0 : 0 ≤ X := by linarith
  have hs : Real.sqrt X ≤ X/8 :=
    (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have hl : Real.log 8 ≤ X/8 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)).trans (by linarith)
  have hxlog : X ≤ X*Real.log k := le_mul_of_one_le_right hX0 hk
  have he : Real.log 8 + (-(7/10)*X*Real.log k+3*C*T) ≤ -Real.sqrt X := by
    nlinarith only [hX0,hs,hl,hxlog,hgrowth]
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 8),Real.exp_add] at hh
  unfold residual delta
  nlinarith only [hh]

/-- The two elementary frequency guards control the radius loss caused
by the actual O(1/k) drift and the chosen error target. -/
theorem radius_decay (C T D ρ0 k X : ℝ) (hk : 0 < k)
    (hfrequency : 8*C*T*D ≤ ρ0*k)
    (herror : 8*C*T ≤ ρ0*Real.exp (Real.sqrt X)) :
    2*C*(D/k+delta X)*T ≤ ρ0/2 := by
  have hf : 8*C*T*(D/k) ≤ ρ0 := by
    calc
      _ = (8*C*T*D)/k := by ring
      _ ≤ ρ0 := (div_le_iff₀ hk).mpr hfrequency
  have he : 8*C*T*delta X ≤ ρ0 := by
    rw [delta,Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr herror
  nlinarith only [hf,he]

def radius (T C D ρ0 k X : ℝ) : C(Icc (0 : ℝ) T,ℝ) :=
  ⟨fun t => ρ0-2*C*(D/k+delta X)*t.val,
    continuous_const.sub (continuous_const.mul continuous_subtype_val)⟩

theorem radius_bounds (T C D ρ0 k X : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hk : 0 < k)
    (hdecay : 2*C*(D/k+delta X)*T ≤ ρ0/2) (t : Icc (0 : ℝ) T) :
    ρ0/2 ≤ radius T C D ρ0 k X t ∧ radius T C D ρ0 k X t ≤ ρ0 := by
  have hs : 0 ≤ 2*C*(D/k+delta X) := by
    exact mul_nonneg (mul_nonneg (by norm_num) hC)
      (add_nonneg (div_nonneg hD hk.le) (delta_pos X).le)
  have hu := mul_nonneg hs t.property.1
  have hl := (mul_le_mul_of_nonneg_left t.property.2 hs).trans hdecay
  change ρ0/2 ≤ ρ0-2*C*(D/k+delta X)*t.val ∧ ρ0-2*C*(D/k+delta X)*t.val ≤ ρ0
  constructor <;> linarith

end EulerPacketCorrectionScalar
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal source truncation floor(k^ϑ), ϑ=10⁻⁶, meets the packet
and correction guards from finitely many fixed-cost bounds. -/

noncomputable section

namespace EulerPacketSourceFrequency

open Real Filter EulerPacketCoarseMajorant EulerPacketCorrectionScalar

def theta : ℝ := 1/1000000
def expansion (k : ℝ) : ℝ := k^theta
def truncation (k : ℝ) : ℕ := Nat.floor (expansion k)
def smallPower (k : ℝ) : ℝ := k^(theta/100)

theorem expansion_pos (k : ℝ) (hk : 0 < k) : 0 < expansion k :=
  Real.rpow_pos_of_pos hk _

theorem truncation_bounds (k : ℝ) (hk : 1 ≤ k) :
    1 ≤ truncation k ∧ expansion k-1 ≤ (truncation k : ℝ) ∧
      (truncation k : ℝ) ≤ expansion k := by
  have hx : 1 ≤ expansion k := Real.one_le_rpow hk (by norm_num [theta])
  exact ⟨(Nat.one_le_floor_iff _).mpr hx,(Nat.sub_one_lt_floor _).le,
    Nat.floor_le (zero_le_one.trans hx)⟩

theorem smallPower_le_expansion (k : ℝ) (hk : 1 ≤ k) : smallPower k ≤ expansion k :=
  Real.rpow_le_rpow_of_exponent_le hk (by norm_num [theta])

theorem smallPower_le_frequency (k : ℝ) (hk : 1 ≤ k) : smallPower k ≤ k := by
  simpa only [Real.rpow_one,smallPower] using
    Real.rpow_le_rpow_of_exponent_le (x := k) hk (by norm_num [theta] : theta/100 ≤ 1)

theorem smallPower_le_gradeCap (k : ℝ) (hk : 1 ≤ k) : smallPower k ≤ k^(1/100 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le hk (by norm_num [theta])

theorem tailBase_frequency (R H C k : ℝ) (hC : 0 ≤ C) (hk : 1 ≤ k)
    (hc : tailPolynomialConstant R H C ≤ smallPower k) :
    tailBase R H C (truncation k) ≤ k^(1/100 : ℝ) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨hn,_,hnx⟩ := truncation_bounds k hk
  calc
    _ ≤ tailPolynomialConstant R H C*(truncation k : ℝ)^222 :=
      tailBase_polynomial_bound R H C hC _ hn
    _ ≤ smallPower k*(expansion k)^222 :=
      mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 222)
        (by positivity) (Real.rpow_pos_of_pos hk0 _).le
    _ = k^(theta/100+theta*222) := by
      unfold smallPower expansion
      rw [← Real.rpow_mul_natCast hk0.le,← Real.rpow_add hk0]
      norm_num
    _ ≤ k^(1/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num [theta])

/-- The source's very small power is below the exponential margin in
the error target exp(-sqrt(k^ϑ)). -/
theorem smallPower_le_exp_sqrt (k : ℝ) (hk : 0 < k) :
    smallPower k ≤ Real.exp (Real.sqrt (expansion k)) := by
  have hx : 0 ≤ expansion k := (expansion_pos k hk).le
  have hl := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at hl
  have hlog : Real.log (expansion k)=theta*Real.log k := Real.log_rpow hk theta
  have hs := Real.sqrt_nonneg (expansion k)
  unfold smallPower
  rw [Real.rpow_def_of_pos hk]
  apply Real.exp_le_exp.mpr
  rw [hlog] at hl
  nlinarith only [hl,hs]

theorem correction_guards (C T D ρ0 k : ℝ) (hk : 1 ≤ k) (hρ : 0 < ρ0)
    (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
    (hgrowth : 12*C*T ≤ smallPower k)
    (hdrift : 8*C*T*D/ρ0 ≤ smallPower k)
    (herror : 8*C*T/ρ0 ≤ smallPower k) :
    2*residual k (expansion k)*Real.exp (3*C*T) ≤ delta (expansion k)/2 ∧
      2*C*(D/k+delta (expansion k))*T ≤ ρ0/2 := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  constructor
  · apply residual_small C T k (expansion k) hX hlog
    have hh := hgrowth.trans (smallPower_le_expansion k hk)
    linarith
  · apply radius_decay C T D ρ0 k (expansion k) hk0
    · have hh := (div_le_iff₀ hρ).mp (hdrift.trans (smallPower_le_frequency k hk))
      nlinarith only [hh]
    · have hh := (div_le_iff₀ hρ).mp (herror.trans (smallPower_le_exp_sqrt k hk0))
      nlinarith only [hh]

/-- Every finite list of fixed source costs fits the required very small
power after one sufficiently large frequency choice. -/
theorem fixed_costs_eventually (cost : Finset ℝ) :
    ∀ᶠ k : ℝ in atTop, 4 ≤ k ∧ 64 ≤ expansion k ∧ 1 ≤ Real.log k ∧
      ∀ c ∈ cost, c ≤ smallPower k := by
  have hpow := _root_.tendsto_rpow_atTop (by norm_num [theta] : 0 < theta/100)
  have hcost : ∀ᶠ k : ℝ in atTop, ∀ c ∈ cost, c ≤ smallPower k := by
    apply (Finset.eventually_all cost).mpr
    intro c _
    exact hpow.eventually_ge_atTop c
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    (_root_.tendsto_rpow_atTop (by norm_num [theta] : 0 < theta)).eventually_ge_atTop 64,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,hcost] with k hk hx hl hc
  exact ⟨hk,hx,hl,hc⟩

end EulerPacketSourceFrequency
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal initialized packet supplies a complete drift-aware
all-order correction budget, from fixed source data and explicit scalar
frequency guards. No solution or energy estimate is assumed. -/

noncomputable section

namespace EulerPacketCorrectionConstants

open EulerPacketCorrectionCoefficients

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]
  (Kc : CorrectionCoefficientBudget D P)

def growth (R H C : ℝ) : ℝ :=
  growthCoefficient D P Kc (2*velocity R H C) (12*velocity R H C*(4*R))

theorem growth_pos (R H C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    0 < growth D P Kc R H C := by
  have hv := velocity_nonneg R H C hR hC
  exact growthCoefficient_pos D P Kc _ _ (by positivity) (by positivity)

end EulerPacketCorrectionConstants

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerParameterWordGevrey EulerPacketCoarseMajorant EulerPacketCorrectionConstants
  EulerPacketCorrectionCoefficients EulerPacketCorrectionScalar EulerPacketSourceFrequency
open scoped ContDiff

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (Cagree : SourceCoefficientAgreement M D)
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (H : EulerTransversePacketPrimary.Budget L)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (W : EulerTransversePacketJoin.Budget.GradeGuards (P := period) L NB)
  (LM : EulerMeanPacketProvider.Budget M 6 L.R)
  (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (joinedSourceCoefficientData period M D τ hτ hτT B hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
  (hδ1 : δ ≤ 1) (hα : 0 < α) (hR : wordRadius (Fin 4) δ ≤ L.R)
  (WP : EulerTransversePacketPrimary.Budget.GradeGuards (P := period) H NB (wordCost (Fin 4) 6 δ*‖ξ‖))
  (S : Scales (Icc (0 : ℝ) M.T))
  (hgrowth : timeProfileChange S.growth hTime=α • L.fullProfile)
  (Kc : CorrectionCoefficientBudget D period)

local notation "cg" => growth D period Kc L.R S.H0 BC.multiplierCost
local notation "dg" => drift L.R S.H0 BC.multiplierCost
local notation "ρg" => initialRadius L.R Kc.M Kc.Rc

/-- Explicit scalar guards suffice because every analytic input to the
all-order correction theorem is supplied by the constructed packet. -/
def initializedAllOrderBudget (k : ℝ) (hk : 4 ≤ k)
    (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
    (htail : tailPolynomialConstant L.R S.H0 BC.termCost ≤ smallPower k)
    (hcoefficient : BC.multiplierCost ≤ smallPower k)
    (hgrowthCost : 12*cg*D.T ≤ smallPower k)
    (hdriftCost : 8*cg*D.T*dg/ρg ≤ smallPower k)
    (herrorCost : 8*cg*D.T/ρg ≤ smallPower k)
    (Ξ : Icc (0 : ℝ) D.T → Space → Space) (hΞ : ∀ t, ContDiff ℝ ∞ (Ξ t))
    (hF : ∀ t x, fderiv ℝ (Ξ t) x = D.F.field t x)
    (hdet : ∀ t x, (EulerPacketPiola.operatorMatrix (D.F.field t x)).det=1) :
    EulerAllOrderDriftCorrection.Budget period D.T_pos
      (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree
        (truncation k) (truncation_bounds k (by linarith)).1 k hk) := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hn := (truncation_bounds k hk1).1
  have hnx := (truncation_bounds k hk1).2.1
  have hR0 := zero_le_one.trans L.radius_bounds.1
  have hM0 := zero_le_one.trans Kc.M_one_le
  have hb := tailBase_frequency L.R S.H0 BC.termCost k BC.termCost_nonneg hk1 htail
  have hc := hcoefficient.trans (smallPower_le_gradeCap k hk1)
  have hx6 : 6 ≤ expansion k := by linarith
  have hcg := growth_pos D period Kc L.R S.H0 BC.multiplierCost hR0 BC.multiplierCost_nonneg
  have hdg := drift_nonneg L.R S.H0 BC.multiplierCost hR0 BC.multiplierCost_nonneg
  have hinit := initialRadius_bounds L.R Kc.M Kc.Rc hR0 hM0 Kc.Rc_nonneg
  have hscalar := correction_guards cg D.T dg ρg k hk1 hinit.1 hX hlog
    hgrowthCost hdriftCost herrorCost
  let ρ := radius D.T cg dg ρg k (expansion k)
  have hρbounds (t : Icc (0 : ℝ) D.T) : ρg/2 ≤ ρ t ∧ ρ t ≤ ρg :=
    radius_bounds D.T cg dg ρg k (expansion k) hcg.le hdg hk0 hscalar.2 t
  have hρ (t : Icc (0 : ℝ) D.T) : 0 < ρ t :=
    (half_pos hinit.1).trans_le (hρbounds t).1
  have hpacket (t : Icc (0 : ℝ) D.T) : ρ t*(4*L.R) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (hρbounds t).2 (by positivity)).trans hinit.2.1
  have hpressure (t : Icc (0 : ℝ) D.T) : 4*Kc.M*(ρ t*Kc.Rc) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hρbounds t).2 Kc.Rc_nonneg) (by positivity)).trans hinit.2.2.1
  refine {
    metric := initializedMetricBudget M D hTime τ hτ hτT B δ hδ ξ hs α Cagree (truncation k) hn k hk 0
    radius := ρ
    growthCoefficient := cg
    delta := delta (expansion k)
    initialRadius := ρg
    spatial := fun q hq => initializedDriftBudget M D hTime τ hτ hτT B δ hδ ξ hs α Cagree
      (truncation k) hn k hk L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth hb
      (expansion k) hc hx6 hnx Kc ρ hρ hpacket hpressure q hq
    growth_bound := ?_
    delta_pos := delta_pos (expansion k)
    delta_le_one := delta_le_one (expansion k)
    radius_pos := hinit.1
    decay := ?_
    scale := ?_
    small := ?_
    radius_eq := ?_
    divergence := ?_ }
  · intro q hq
    exact (initializedDriftBudget_growth M D hTime τ hτ hτT B δ hδ ξ hs α Cagree
      (truncation k) hn k hk L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth hb
      (expansion k) hc hx6 hnx Kc ρ hρ hpacket hpressure q hq).le
  · intro q hq
    exact hscalar.2
  · intro q hq
    exact hinit.2.2.2
  · intro q hq
    exact hscalar.1
  · intro q hq t
    rfl
  · exact initializedCorrectionData_divergence M D hTime τ hτ hτT B δ hδ ξ hs α Cagree
      (truncation k) hn k hk Ξ hΞ hF hdet

end EulerPacketTerminalDatum
end
end EulerChunkUnit


