-- Prove2me | Definitions.hex_5f.hex_2d.Def_EulerChunk3641_017hb
-- name    : EulerChunk3641_017hb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:39:17.775021+00:00
-- url     : https://prove2.me/theorems/5f2db7fb-ec2d-57ad-81df-7152934a8bf5
-- title:
--   EulerChunk3641_017hb
-- statement:
--   EulerChunk3641_017hb is a chunk of the Euler equation development, importing only the published server module Def_EulerChunk3641_017ha. It continues the Euler sequence with the original source budgets producing actual correction budgets for all sufficiently large frequencies, as primary estimates, coefficient estimates, radius guards and frequency guards are conclusions of the construction for the mean, forced transverse and nonlinear packet estimates. $$\mathrm{Euler}$$ The unit statements are preserved verbatim from the canonical chunk modulo imports. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017ha (job c374f918 PUBLISHED run465, server sha 818394e8); all 116 canonical imports stripped including the trailing-import trap block; hog grep zero (_path/Field.congr absent); FULL expanded guard ZERO including comments, maxHeartbeats absent, universe-annotation zero; gate474 own olean-deleted rebuild EXIT0 Built 3.6s WALL 5s pinned v4.33.1 shared-cache Euler sandbox (SERVER-refreshed 017gb/017ha oleans), FULL64 recomputed fresh and equal to gate465 collateral strip d926db86 by identity per keeper report-017hbstaging.md (gate465 RC=1 was stale-sandbox stale-017gb collateral, never posted).

import Definitions.hex_e0.hex_47.Def_EulerChunk3641_017ha

section EulerChunkUnit

/-! The original source budgets produce actual correction budgets for all
sufficiently large frequencies. Primary estimates, coefficient estimates,
radius guards and frequency guards are conclusions of the construction. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set Filter EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerPacketCoarseMajorant EulerPacketCorrectionConstants EulerPacketCorrectionScalar
  EulerPacketSourceFrequency
open scoped ContDiff

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  {Rm : ℝ} (LM : EulerMeanPacketProvider.Budget M 6 Rm)
  (Cagree : SourceCoefficientAgreement M D)
  (Ξ : Icc (0 : ℝ) D.T → Space → Space) (hΞ : ∀ t, ContDiff ℝ ∞ (Ξ t))
  (hF : ∀ t x, fderiv ℝ (Ξ t) x = D.F.field t x)
  (hdet : ∀ t x, (EulerPacketPiola.operatorMatrix (D.F.field t x)).det=1)

include hδ1 hα L NB LM hΞ hF hdet

/-- One source-dependent initial radius and growth constant work at all
sufficiently large frequencies for the literal truncation floor(k^ϑ). -/
theorem initialized_correction_budgets_eventually :
    ∃ ρ0 C : ℝ, 0 < ρ0 ∧ 0 < C ∧ ∀ᶠ k : ℝ in atTop,
      ∃ (hk : 4 ≤ k) (hn : 1 ≤ truncation k)
        (Q : EulerAllOrderDriftCorrection.Budget period D.T_pos
          (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree
            (truncation k) hn k hk)),
        Q.delta=delta (expansion k) ∧ Q.initialRadius=ρ0 ∧ Q.growthCoefficient=C := by
  classical
  let BC := joinedCoefficientBudget period M D hTime τ hτ hτT B NB
  let Kc := L.correctionCoefficients NB period
  obtain ⟨L',H',N',M',hprofile,wj,wm,wp,hterminal,hcost,hrc⟩ :=
    exists_initialized_budgets LM L NB BC δ ξ
  let S := Scales.ofTimeProfile L.fullProfile L.fullProfile_pos hTime.symm α hα
  have hgrowth : timeProfileChange S.growth hTime=α • L'.fullProfile := by
    rw [hprofile]
    exact Scales.ofTimeProfile_growth L.fullProfile L.fullProfile_pos hTime.symm α hα
  let cg := growth D period Kc L'.R S.H0 BC.multiplierCost
  let dg := drift L'.R S.H0 BC.multiplierCost
  let ρ0 := initialRadius L'.R Kc.M Kc.Rc
  have hρ : 0 < ρ0 := (initialRadius_bounds L'.R Kc.M Kc.Rc
    (zero_le_one.trans L'.radius_bounds.1) (zero_le_one.trans Kc.M_one_le) Kc.Rc_nonneg).1
  have hcg : 0 < cg := growth_pos D period Kc L'.R S.H0 BC.multiplierCost
    (zero_le_one.trans L'.radius_bounds.1) BC.multiplierCost_nonneg
  refine ⟨ρ0,cg,hρ,hcg,?_⟩
  filter_upwards [fixed_costs_eventually
    ({tailPolynomialConstant L'.R S.H0 BC.termCost,BC.multiplierCost,
      12*cg*D.T,8*cg*D.T*dg/ρ0,8*cg*D.T/ρ0} : Finset ℝ)] with k hk
  obtain ⟨hk,hX,hlog,hc⟩ := hk
  have hn : 1 ≤ truncation k := (truncation_bounds k (by linarith)).1
  let Q := initializedAllOrderBudget M D hTime τ hτ hτT B δ hδ ξ hs α Cagree
    L' H' N' wj M' wm BC hrc hcost hδ1 hα hterminal wp S hgrowth Kc k hk hX hlog
    (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp [cg]))
    (hc _ (by simp [cg,dg,ρ0])) (hc _ (by simp [cg,ρ0]))
    Ξ hΞ hF hdet
  refine ⟨hk,hn,Q,?_,?_,?_⟩ <;>
    simp only [Q,initializedAllOrderBudget,ρ0,cg]

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! Joint parity of the actual terminal-history primary and its continuation.
The compact terminal wave supplies the odd input without an additional
assumption on the constructed solution. -/

noncomputable section

namespace EulerTransversePacketPrimary

open Set EulerSmoothLimit EulerTransversePacketProvider EulerPacketCylinderField
  EulerPacketProfileRecursion EulerLpCylinderTranslation EulerCylinderFieldReflection

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)
  (O : Operators) (hcorrector : O.curlCorrector = D.curlCorrector P)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (hY : reflection P (Y.value : CylinderL2 P U) = -(Y.value : CylinderL2 P U))

include hcorrector hSym hF hM hH hY

theorem profileParity :
    ProfileParity D.T (primaryProfile O (vector τ hτ hτT B Y) (scalar τ hτ hτT B Y)) where
  high := vector_odd τ hτ hτT B Y hSym hF hM hH hY
  mean := JointOdd.zero D.T
  corrector := by
    intro t x θ
    change O.curlCorrector (vector τ hτ hτT B Y) (t,(-x,-θ)) =
      -O.curlCorrector (vector τ hτ hτT B Y) (t,(x,θ))
    rw [hcorrector]
    exact curlCorrector_odd τ hτ hτT B Y hSym hF hM hH hY t x θ
  pressure := scalarGradient_odd τ hτ hτT B Y hSym hF hM hH hY
  highPressure := scalar_even τ hτ hτT B Y hSym hF hM hH hY
  meanPressure _ _ _ := rfl

end EulerTransversePacketPrimary

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerTransversePacketPrimary

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)
  (O : Operators) (hcorrector : O.curlCorrector = D.curlCorrector period)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hH : ∀ t x, B.H.field t (-x) = B.H.field t x)

include hcorrector hSym hF hM hH

theorem primary_profile_parity :
    ProfileParity D.T (primaryProfile O
      (vector τ hτ hτT B (initialData D δ hδ ξ hs))
      (scalar τ hτ hτT B (initialData D δ hδ ξ hs))) :=
  profileParity τ hτ hτT B (initialData D δ hδ ξ hs) O hcorrector hSym hF hM hH
    (terminal_reflection δ hδ ξ)

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every initialized profile inherits reflection parity from the actual
terminal wave and the prescribed source coefficient symmetries. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

include hTime in
theorem initializedProfiles_parity (eM : EulerMeanPacketProvider.EvenData M)
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hBH : ∀ t x, B.H.field t (-x) = B.H.field t x) (p : ℕ) :
    ProfileParity M.T (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α p) := by
  have hp := primary_profile_parity τ hτ hτT B δ hδ (α • ξ) hs
    (joinedSourceOperators period M D τ hτ hτT B) rfl hSym hF hDM hBH
  have hpM : ProfileParity M.T
      (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs)) :=
    hp.changeTime hTime.symm
  exact joinedSourceProfiles_parity period M D hTime τ hτ hτT B
    (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs))
    eM hSym hF hDM hBH hpM p

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual finite packet velocities and residual tails preserve the joint
odd parity of the constructed profiles. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset ContinuousLinearMap EulerSmoothLimit EulerPacketPointJets
  EulerPacketProfileRecursion EulerFiniteGrades

namespace JointOdd

variable {T : ℝ} {f : VectorField}

theorem smul (hf : JointOdd T f) (c : ℝ) : JointOdd T (c • f) := by
  intro t x θ
  change c • f (t,(-x,-θ)) = -(c • f (t,(x,θ)))
  rw [hf,smul_neg]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (hf : ∀ i ∈ s, JointOdd T (f i)) : JointOdd T (fun z => ∑ i ∈ s, f i z) := by
  intro t x θ
  rw [← sum_neg_distrib]
  exact sum_congr rfl (fun i hi => hf i hi t x θ)

theorem matrix_apply (hf : JointOdd T f) (A : Domain → Space →L[ℝ] Space)
    (hA : ∀ (t : Icc (0 : ℝ) T) x θ, A (t,(-x,-θ)) = A (t,(x,θ))) :
    JointOdd T (fun z => A z (f z)) := by
  intro t x θ
  change A (t,(-x,-θ)) (f (t,(-x,-θ))) = -(A (t,(x,θ)) (f (t,(x,θ))))
  rw [hA,hf,map_neg]

theorem truncate (N : ℕ) (f : ℕ → VectorField)
    (hf : ∀ i, i ≤ N → JointOdd T (f i)) (i : ℕ) :
    JointOdd T (EulerFiniteGrades.truncate N f i) := by
  by_cases hi : i ≤ N
  · rw [truncate_of_le N i f hi]
    exact hf i hi
  · rw [truncate_of_gt N i f (by omega)]
    exact JointOdd.zero T

theorem assemble (N : ℕ) (f c : ℕ → VectorField)
    (hf : ∀ i, i ≤ N → JointOdd T (f i)) (hc : ∀ i, i ≤ N → JointOdd T (c i))
    (i : ℕ) : JointOdd T (EulerFiniteGrades.assemble N f c i) := by
  cases i with
  | zero =>
    simpa only [EulerFiniteGrades.assemble,shiftUp,add_zero] using JointOdd.truncate N f hf 0
  | succ i =>
    exact (JointOdd.truncate N f hf (i+1)).add (JointOdd.truncate N c hc i)

theorem fieldSum (N : ℕ) (κ : ℝ) (f : ℕ → VectorField)
    (hf : ∀ i, i ≤ N → JointOdd T (f i)) : JointOdd T (EulerPacketPointJets.fieldSum N κ f) :=
  JointOdd.sum (range (N+1)) (fun i => κ^i • f i)
    (fun i hi => (hf i (by have := mem_range.mp hi; omega)).smul (κ^i))

end JointOdd

variable {P T : ℝ} [Fact (0 < P)]

theorem Field.linearPart_odd {f ft : VectorField} (G : Field P T f)
    (Gt : Field P T ft) (hT : 0 < T) (hdt : TimeDerivative hT.le G Gt)
    (hf : JointOdd T f) (M : Domain → Space →L[ℝ] Space)
    (hM : ∀ (t : Icc (0 : ℝ) T) x θ, M (t,(-x,-θ)) = M (t,(x,θ))) :
    JointOdd T (fun z => EulerPacketPointJets.linearPart (M z) (slicedJet (Icc (0 : ℝ) T) f z)) := by
  have ht := G.timeDerivative_odd Gt hT hdt hf
  intro t x θ
  change (slicedJet (Icc (0 : ℝ) T) f (t,(-x,-θ))).2 timeDirection +
      M (t,(-x,-θ)) (f (t,(-x,-θ))) =
    -((slicedJet (Icc (0 : ℝ) T) f (t,(x,θ))).2 timeDirection + M (t,(x,θ)) (f (t,(x,θ))))
  simp only [G.slicedJet_temporal hT Gt hdt,ht t x θ,hM t x θ,hf t x θ,map_neg,neg_add]

theorem slowPressure_odd (f : ScalarField) (I : Domain → Space →L[ℝ] Space)
    (hf : JointOdd T (pressureGradient f))
    (hI : ∀ (t : Icc (0 : ℝ) T) x θ, I (t,(-x,-θ)) = I (t,(x,θ))) :
    JointOdd T (fun z => slowPressure (I z) (pressureJet f z)) := by
  intro t x θ
  change (I (t,(-x,-θ))).adjoint (pressureGradient f (t,(-x,-θ))) =
    -((I (t,(x,θ))).adjoint (pressureGradient f (t,(x,θ))))
  rw [hI,hf,map_neg]

variable {O : Operators} {p : ℕ} {a : ℕ → Profile}

theorem PrefixFields.nonlinearGrade_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (hp : 1 ≤ p) (E : CoefficientEven T O) (M n : ℕ) :
    JointOdd T (fun z => nonlinearGrade M n (O.inverseFrame z) (O.normal z) (knownJets O p a z)) := by
  have hs (i j : ℕ) := (F.knownJet O hp j).slowAdvection_odd O.inverseFrame E.inverse
    (H.knownJet_value_odd (O := O) hp i) (H.knownJet_value_odd (O := O) hp j)
  have ha (i j : ℕ) := (F.knownJet O hp j).fastAdvection_odd O.normal E.normal
    (H.knownJet_value_odd (O := O) hp i) (H.knownJet_value_odd (O := O) hp j)
  exact (JointOdd.convolution M n _ hs).add (JointOdd.convolution M (n+1) _ ha)

namespace ProfileParity

variable {N : ℕ} (H : ∀ i, i ≤ N → ProfileParity T (a i))

include H

theorem assembledVelocity_odd (i : ℕ) : JointOdd T (assembledVelocity N a i) :=
  JointOdd.assemble N _ _ (fun j hj => (H j hj).high.add (H j hj).mean)
    (fun j hj => (H j hj).corrector) i

theorem velocity_odd (κ : ℝ) : JointOdd T (fieldSum (N+1) κ (assembledVelocity N a)) :=
  JointOdd.fieldSum (N+1) κ _ (fun i _ => assembledVelocity_odd H i)

end ProfileParity

namespace ProfileRegularity

variable {N : ℕ} {S : Set Space} (hT : 0 < T)
  (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le S (a i))
  (H : ∀ i, i ≤ N → ProfileParity T (a i)) (C : CoefficientData P T O)
  (E : CoefficientEven T O) (ha : a 0 = 0)

include hT G H C E ha

theorem recursiveTail_odd (n : ℕ) (hn : N+1 ≤ n) :
    JointOdd T (fun z => recursiveGrade O N a z n) := by
  let F := prefixThrough hT G
  let Hpre : PrefixOdd T (N+1) a :=
    ProfileParity.prefixOdd (fun i (hi : i < N+1) => H i (by omega))
  have hL : JointOdd T (fun z =>
      linearPart (O.strain z) (slicedJet O.interval (a N).corrector z)) := by
    rw [C.interval_eq]
    exact (G N le_rfl).corrector.linearPart_odd (G N le_rfl).correctorDerivative hT
      (G N le_rfl).corrector_time (H N le_rfl).corrector O.strain E.strain
  have hQ := slowPressure_odd (a N).highPressure O.inverseFrame (H N le_rfl).pressure E.inverse
  have hlinear : JointOdd T (fun z => if n=N+1 then
      linearPart (O.strain z) (slicedJet O.interval (a N).corrector z) +
      slowPressure (O.inverseFrame z) (pressureJet (a N).highPressure z) else 0) := by
    intro t x θ
    by_cases he : n=N+1
    · simp only [he,ite_true]
      exact (hL.add hQ) t x θ
    · simp only [he,ite_false,neg_zero]
  have hnonlinear := F.nonlinearGrade_odd Hpre (by omega) E (N+1) n
  exact (hlinear.add hnonlinear).congr
    (fun t x θ => recursiveGrade_tail O N n hn a ha (t,(x,θ)))

theorem residualTail_odd (κ : ℝ) :
    JointOdd T (fun z => ∑ n ∈ Ico (N+1) (2*N+3), κ^n • recursiveGrade O N a z n) :=
  JointOdd.sum (Ico (N+1) (2*N+3)) (fun n => κ^n • (fun z => recursiveGrade O N a z n))
    (fun n hn => (recursiveTail_odd hT G H C E ha n (mem_Ico.mp hn).1).smul (κ^n))

end ProfileRegularity
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Oddness of actual cylinder paths is preserved by scalar multiplication,
time identification, and multiplication by an even matrix coefficient. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerCylinderFieldReflection
  EulerPacketPointJets

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

abbrev ReflectionOdd (G : Field P T raw) : Prop :=
  ∀ t : Icc (0 : ℝ) T, reflection P (G.path t) = -G.path t

theorem reflectionOdd_of_raw (G : Field P T raw) (h : JointOdd T raw) : G.ReflectionOdd :=
  fun t => G.reflection_neg_of_raw_odd t (h t)

theorem ReflectionOdd.raw_odd {G : Field P T raw} (h : G.ReflectionOdd) : JointOdd T raw :=
  fun t => G.raw_odd_of_reflection_neg t (h t)

theorem ReflectionOdd.smul {G : Field P T raw} (h : G.ReflectionOdd) (c : ℝ) :
    (G.smul c).ReflectionOdd := by
  intro t
  change reflection P (c • G.path t) = -(c • G.path t)
  rw [map_smul,h t,smul_neg]

theorem ReflectionOdd.changeTime {G : Field P T raw} (h : G.ReflectionOdd)
    {T' : ℝ} (he : T=T') : (G.changeTime he).ReflectionOdd := by
  subst T'
  exact h

theorem ReflectionOdd.multiply {G : Field P T raw} (h : G.ReflectionOdd)
    {a : Domain → Space →L[ℝ] Space} (A : MatrixCoefficient T a)
    (ha : ∀ (t : Icc (0 : ℝ) T) x θ, a (t,(-x,-θ)) = a (t,(x,θ))) :
    (A.multiply G).ReflectionOdd :=
  (A.multiply G).reflectionOdd_of_raw (h.raw_odd.matrix_apply a ha)

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal initialized packet and its exact residual tail are odd
as actual cylinder L² paths, before and after coordinate normalization. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketPointJets
  EulerCylinderFieldReflection

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (eM : EulerMeanPacketProvider.EvenData M)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hBH : ∀ t x, B.H.field t (-x) = B.H.field t x)

include hTime eM hSym hF hDM hBH

theorem initializedVelocity_odd (N : ℕ) (κ : ℝ) :
    JointOdd M.T (fieldSum (N+1) κ
      (assembledVelocity N (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α))) :=
  ProfileParity.velocity_odd
    (fun i _ => initializedProfiles_parity M D hTime τ hτ hτT B δ hδ ξ hs α
      eM hSym hF hDM hBH i) κ

theorem initializedPacketField_odd (N : ℕ) (κ : ℝ) :
    (initializedPacketField M D hTime τ hτ hτT B δ hδ ξ hs α N κ).ReflectionOdd := by
  apply Field.reflectionOdd_of_raw
  exact (initializedVelocity_odd M D hTime τ hτ hτT B δ hδ ξ hs α
    eM hSym hF hDM hBH N κ).matrix_apply _
    (joinedSourceCoefficientEven period M D τ hτ hτT B hF hDM).inverse

theorem initializedNormalizedField_odd (N : ℕ) (k : ℝ) :
    (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k).ReflectionOdd :=
  ((initializedPacketField_odd M D hTime τ hτ hτT B δ hδ ξ hs α
    eM hSym hF hDM hBH N k⁻¹).smul k).changeTime hTime

theorem initializedResidualField_odd (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) (hκ : κ ≠ 0) :
    (initializedResidualField M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN κ hκ).ReflectionOdd := by
  let a := initializedProfiles M D τ hτ hτT B δ hδ ξ hs α
  let G := fun (i : ℕ) (_ : i ≤ N) =>
    initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i
  have H : ∀ i, i ≤ N → ProfileParity M.T (a i) :=
    fun i _ => initializedProfiles_parity M D hTime τ hτ hτT B δ hδ ξ hs α
      eM hSym hF hDM hBH i
  have ha : a 0 = 0 := profiles_zero _ _
  have htail := ProfileRegularity.residualTail_odd M.T_pos G H
    (joinedSourceCoefficientData period M D τ hτ hτT B hTime)
    (joinedSourceCoefficientEven period M D τ hτ hτT B hF hDM) ha κ
  intro t
  exact (ProfileRegularity.tailSumField M.T_pos G
    (joinedSourceCoefficientData period M D τ hτ hτT B hTime) ha κ).reflection_neg_of_raw_odd
    t (htail t)

theorem initializedNormalizedResidualField_odd (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    (initializedNormalizedResidualField M D hTime τ hτ hτT B δ hδ ξ hs α
      Cagree N hN k hk).ReflectionOdd := by
  have h := initializedResidualField_odd M D hTime τ hτ hτT B δ hδ ξ hs α
    eM hSym hF hDM hBH Cagree N hN k⁻¹ (inv_ne_zero (by linarith))
  exact ((h.multiply (joinedSourceCoefficientData period M D τ hτ hτT B hTime).inverse
    (joinedSourceCoefficientEven period M D τ hτ hτT B hF hDM).inverse).smul k).changeTime hTime

end EulerPacketTerminalDatum
end
end EulerChunkUnit


