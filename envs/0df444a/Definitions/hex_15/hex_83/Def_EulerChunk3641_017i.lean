-- Prove2me | Definitions.hex_15.hex_83.Def_EulerChunk3641_017i
-- name    : EulerChunk3641_017i
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:43:23.239193+00:00
-- url     : https://prove2.me/theorems/1583acdf-75c3-5ffb-ae3e-0ade541c9aa0
-- title:
--   EulerChunk3641_017i
-- statement:
--   EulerChunk3641_017i is a chunk of the Euler equation development, importing only the published server module Def_EulerChunk3641_017hb. It continues the Euler sequence (POST-SEQUENCE row104, order idx120, pred 017hb row103, 3 units). $$\mathrm{Euler}$$ The unit statements are preserved verbatim from the canonical chunk modulo imports. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017hb (job 7160199e PUBLISHED run476 2nd poll, server sha d926db86, tid 5f2db7fb); all 117 canonical imports stripped including the trailing-import trap block (118-line header removed); hog grep zero (_path/Field.congr absent); FULL expanded guard ZERO including comments, maxHeartbeats absent, universe-annotation zero; keeper prestage 55381eb5 COMPLETE per report-017istaging.md (body byte-identical from first section EulerChunkUnit, sole L1 Def_EulerChunk3641_017hb SERVER); gate476 own olean-deleted rebuild EXIT0 Built 7.7s WALL 9s pinned v4.33.1 shared-cache Euler sandbox, FULL64 recomputed fresh == keeper metadata.

import Definitions.hex_5f.hex_2d.Def_EulerChunk3641_017hb

section EulerChunkUnit

/-! The source deformation symmetries imply the literal parity of the
correction coefficients, including the odd differentiated quadratic term. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerPacketCylinderField EulerPacketProfileRecursion
open scoped ContDiff

theorem fderiv_neg_of_even {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiff ℝ ∞ f)
    (he : ∀ x, f (-x) = f x) (x : E) : fderiv ℝ f (-x) = -fderiv ℝ f x := by
  have hfun : (fun y => f (-y)) = f := funext he
  have hd := ((hf.differentiable (by simp) (-x)).hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).neg)
  have hh : fderiv ℝ f x = -fderiv ℝ f (-x) := by
    simpa only [Function.comp_def,hfun,comp_neg,comp_id] using hd.fderiv
  simpa only [neg_neg] using (congrArg Neg.neg hh).symm

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)

include hF hM in
theorem frameTime_even (t : Icc (0 : ℝ) D.T) (x : Space) :
    D.F₁.field t (-x) = D.F₁.field t x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [D.strain_equation,D.strain_equation,hM,hF]

variable (P : ℝ) [Fact (0 < P)]

include hF in
theorem metricTower_even (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((metricTower D P).coefficient t).coefficient (-x) =
      ((metricTower D P).coefficient t).coefficient x := by
  simp only [metricTower_apply,Prod.fst_neg,D.inverse_even hF]

include hF hM in
theorem linearTower_even (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((linearTower D P).coefficient t).coefficient (-x) =
      ((linearTower D P).coefficient t).coefficient x := by
  simp only [linearTower_apply,Prod.fst_neg,D.inverse_even hF,frameTime_even D hF hM]

include hF in
theorem quadraticTower_odd (κ : ℝ) (t : Icc (0 : ℝ) D.T) (i : Fin 3) (x : LiftDomain P) :
    ((quadraticTower D P κ i).coefficient t).coefficient (-x) =
      -((quadraticTower D P κ i).coefficient t).coefficient x := by
  rw [quadraticTower_apply,quadraticTower_apply]
  simp only [Prod.fst_neg,D.inverse_even hF,
    fderiv_neg_of_even (D.F.field t : Space → Space →L[ℝ] Space) (D.F.smooth t) (hF t),
    neg_apply,comp_neg,smul_neg]

include hF hM in
theorem correctionParityData (κ : ℝ) (hκ : |κ| ≤ 1) {z r : VectorField}
    (Z : Field P D.T z) (G : Field P D.T r)
    (hZ : JointOdd D.T z) (hG : JointOdd D.T r) :
    EulerCorrectionAssembly.ParityData P (correctionDataOfFields D P κ hκ Z G) where
  metric := metricTower_even D hF P
  linear := linearTower_even D hF hM P
  quadratic := quadraticTower_odd D hF P κ
  approximation t := by
    have h := Z.reflection_neg_of_raw_odd t (hZ t)
    change -EulerCylinderFieldReflection.reflection P (Z.path t) = Z.path t
    rw [h,neg_neg]
  residual t := by
    have h := G.reflection_neg_of_raw_odd t (hG t)
    change -EulerCylinderFieldReflection.reflection P (G.path t) = G.path t
    rw [h,neg_neg]

end EulerPacketCorrectionCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual initialized correction data have all the joint parities
required by the drift-aware correction and pressure construction. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketCorrectionCoefficients
  EulerCylinderFieldReflection

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

theorem initializedCorrectionParityData (eM : EulerMeanPacketProvider.EvenData M)
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hBH : ∀ t x, B.H.field t (-x) = B.H.field t x)
    (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N)
    (k : ℝ) (hk : 4 ≤ k) :
    EulerCorrectionAssembly.ParityData period
      (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk) := by
  refine {
    metric := metricTower_even D hF period
    linear := linearTower_even D hF hDM period
    quadratic := quadraticTower_odd D hF period k⁻¹
    approximation := ?_
    residual := ?_ }
  · intro t
    change -reflection period
      ((initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k).path t) = _
    rw [initializedNormalizedField_odd M D hTime τ hτ hτT B δ hδ ξ hs α
      eM hSym hF hDM hBH N k t,neg_neg]
    rfl
  · intro t
    change -reflection period
      ((initializedNormalizedResidualField M D hTime τ hτ hτT B δ hδ ξ hs α
        Cagree N hN k hk).path t) = _
    rw [initializedNormalizedResidualField_odd M D hTime τ hτ hτT B δ hδ ξ hs α
      eM hSym hF hDM hBH Cagree N hN k hk t,neg_neg]
    rfl

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! Source budgets and the actual initialized residual construct exact
corrected lifted packets at every sufficiently large frequency. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open Set EulerAllOrderCorrectionData EulerLiftedGradientSpace EulerGevreyMetricEstimate
  EulerCorrectionOperators EulerSobolevCoefficientPressure EulerVolterraConvolution
  EulerCorrectionAssembly EulerCylinderReflection EulerCorrectionResidualCancellation

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} (hT : 0 < T) (A : Data P T)

/-- The output fields and all their properties are conclusions of the
constructed correction and the verified approximate residual. -/
structure ExactLiftedPacket (B : Budget P hT A) where
  velocity : FieldTower P T
  pressure : FieldTower P T
  zero_initial_correction : ∀ q,
    velocity.realization q ⟨0,le_rfl,hT.le⟩-A.approximation.realization q ⟨0,le_rfl,hT.le⟩=0
  divergence : ∀ t, velocity.field t ∈ divergenceFreeSpace P A.κ A.direction
  gradient : ∀ t, pressure.field t ∈ gradientSpace P A.κ A.direction
  energy : ∀ (n : ℕ) t,
    energyNorm P n (by omega : n+6 ≤ (n+6)+1) (B.radius t) (B.metric.operatorPath P t)
        (velocity.realization ((n+6)+1) t-A.approximation.realization ((n+6)+1) t) ≤
      2*(B.spatial (n+6) (by omega)).full.residual*Real.exp (3*B.growthCoefficient*t.val) ∧
    energyNorm P n (by omega : n+6 ≤ (n+6)+1) (B.radius t) (B.metric.operatorPath P t)
        (velocity.realization ((n+6)+1) t-A.approximation.realization ((n+6)+1) t) ≤ B.delta/2
  equation : ∀ (q : ℕ) (hq : 6 ≤ q) t (ht : t ∈ Ioo 0 T),
    HasDerivAt (extendPath T hT.le (velocity.realization q))
      (-nonlinearity P (A.atOrder P q) hq ⟨t,ht.1.le,ht.2.le⟩
        (velocity.realization (q+1) ⟨t,ht.1.le,ht.2.le⟩)-
        coefficientSobolevOperator P (A.metric.jet q ⟨t,ht.1.le,ht.2.le⟩)
          (pressure.realization q ⟨t,ht.1.le,ht.2.le⟩)) t

variable {hT A}

def exactPacketOfResidual (B : Budget P hT A) (R : ApproximationResidual P hT A) :
    ExactLiftedPacket P hT A B where
  velocity := B.correctedFieldTower P
  pressure := B.correctedPressureTower P R
  zero_initial_correction q := by rw [B.correctedFieldTower_initial P q,sub_self]
  divergence := B.correctedFieldTower_divergence P
  gradient := B.correctedPressureTower_gradient P R
  energy := B.correctedFieldTower_error_energy P
  equation := B.correctedFieldTower_hasDerivAt P R

theorem exactPacketOfResidual_velocity_odd (B : Budget P hT A)
    (R : ApproximationResidual P hT A) (E : ParityData P A) (t : Icc (0 : ℝ) T) :
    -reflection P ((exactPacketOfResidual P B R).velocity.field t) =
      (exactPacketOfResidual P B R).velocity.field t := by
  change -reflection P (A.approximation.field t+B.commonPath P t) =
    A.approximation.field t+B.commonPath P t
  rw [map_add,neg_add,E.approximation,B.commonPath_odd P E]

end EulerAllOrderDriftCorrection

namespace EulerPacketTerminalDatum

open Set Filter EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerAllOrderDriftCorrection
  EulerPacketCorrectionScalar EulerPacketSourceFrequency EulerCylinderReflection
open scoped ContDiff

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

def initializedExactPacket (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (Q : Budget period D.T_pos
      (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk)) :
    ExactLiftedPacket period D.T_pos
      (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk) Q :=
  exactPacketOfResidual period Q
    (initializedApproximationResidual M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk)

theorem initializedExactPacket_velocity_odd
    (eM : EulerMeanPacketProvider.EvenData M)
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hBH : ∀ t x, B.H.field t (-x) = B.H.field t x)
    (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N)
    (k : ℝ) (hk : 4 ≤ k)
    (Q : Budget period D.T_pos
      (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk))
    (t : Icc (0 : ℝ) D.T) :
    -reflection period
      ((initializedExactPacket M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk Q).velocity.field t) =
      (initializedExactPacket M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk Q).velocity.field t :=
  exactPacketOfResidual_velocity_odd period Q _
    (initializedCorrectionParityData M D hTime τ hτ hτT B δ hδ ξ hs α
      eM hSym hF hDM hBH Cagree N hN k hk) t

/-- No inverse budget, residual equation or pressure is postulated here.
The original source data construct the budget and the exact corrected pair
for every sufficiently large frequency, with fixed positive radius and cost. -/
theorem initialized_exact_lifted_packets_eventually
    (hδ1 : δ ≤ 1) (hα : 0 < α)
    (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
    (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
    {Rm : ℝ} (LM : EulerMeanPacketProvider.Budget M 6 Rm)
    (Cagree : SourceCoefficientAgreement M D)
    (Ξ : Icc (0 : ℝ) D.T → Space → Space) (hΞ : ∀ t, ContDiff ℝ ∞ (Ξ t))
    (hF : ∀ t x, fderiv ℝ (Ξ t) x = D.F.field t x)
    (hdet : ∀ t x, (EulerPacketPiola.operatorMatrix (D.F.field t x)).det=1) :
    ∃ ρ0 C : ℝ, 0 < ρ0 ∧ 0 < C ∧ ∀ᶠ k : ℝ in atTop,
      ∃ (hk : 4 ≤ k) (hn : 1 ≤ truncation k)
        (Q : Budget period D.T_pos
          (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree (truncation k) hn k hk)),
        Q.delta=delta (expansion k) ∧ Q.initialRadius=ρ0 ∧ Q.growthCoefficient=C ∧
          Nonempty (ExactLiftedPacket period D.T_pos
            (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree (truncation k) hn k hk) Q) := by
  obtain ⟨ρ0,C,hρ,hC,he⟩ := initialized_correction_budgets_eventually M D hTime τ hτ hτT B
    δ hδ hδ1 ξ hs α hα L NB LM Cagree Ξ hΞ hF hdet
  refine ⟨ρ0,C,hρ,hC,?_⟩
  filter_upwards [he] with k hk
  obtain ⟨hk,hn,Q,hδQ,hρQ,hCQ⟩ := hk
  exact ⟨hk,hn,Q,hδQ,hρQ,hCQ,
    ⟨initializedExactPacket M D hTime τ hτ hτT B δ hδ ξ hs α Cagree (truncation k) hn k hk Q⟩⟩

end EulerPacketTerminalDatum
end
end EulerChunkUnit


