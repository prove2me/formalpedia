-- Prove2me | Definitions.hex_19.hex_09.Def_EulerChunk3641_017bzu
-- name    : EulerChunk3641_017bzu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:26:32.704295+00:00
-- url     : https://prove2.me/theorems/1909f3a2-165c-5ad7-9b71-d9fcdfe7f51f
-- title:
--   EulerChunk3641_017bzu
-- statement:
--   EulerChunk3641_017bzu is the Euler3641 successor chunk importing the published Def_EulerChunk3641_017au module, continuing the joined-source profile development (canonical 017bz body, imports repointed to the published predecessor).

import Definitions.hex_39.hex_39.Def_EulerChunk3641_017au
section EulerChunkUnit

/-! A single fixed radius bounds all recursively constructed joined-source profiles. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerParameterWordGevrey

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hTime : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (N : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (W : EulerTransversePacketJoin.Budget.GradeGuards (P := P) L N)
  (LM : EulerMeanPacketProvider.Budget M 6 L.R)
  (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (joinedSourceCoefficientData P M D τ hτ hτT B hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
  (S : Scales (Icc (0 : ℝ) M.T)) (α : ℝ) (hα : 0 < α)
  (hgrowth : timeProfileChange S.growth hTime = α • L.fullProfile)
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)
  (hprimaryBudget : ProfileBudget hprimary S L.R 1)
  (hprimaryMean : primary.mean = 0)
  (hprimaryTangent : ∀ (t : Icc (0 : ℝ) M.T) x θ,
    inner ℝ (D.normalField (t,(x,θ))) (primary.high (t,(x,θ))) = 0)

include N W LM WM BC hRc hcost hα hgrowth hprimaryBudget hprimaryMean hprimaryTangent

/-- The hypotheses are fixed source budgets and the primary estimate. No
later-grade forcing or solution estimate is assumed. -/
theorem joinedSource_profile_budgets (p : ℕ) : 1 ≤ p →
    ProfileBudget (joinedSourceProfileWitness P M D hTime τ hτ hτT B primary hprimary p) S L.R p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hp1 : p = 1
    · subst p
      apply hprimaryBudget.of_profile_eq M.T_pos
      simp only [joinedSourceProfiles,profiles_one]
    have hp2 : 2 ≤ p := by omega
    let a := joinedSourceProfiles P M D τ hτ hτT B primary
    let O := joinedSourceOperators P M D τ hτ hτT B
    let C := joinedSourceCoefficientData P M D τ hτ hτT B hTime
    let G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i) :=
      fun i _ => joinedSourceProfileWitness P M D hTime τ hτ hτT B primary hprimary i
    have hG : ∀ i (hi : i < p), 1 ≤ i → ProfileBudget (G i hi) S L.R i :=
      fun i hi hi1 => ih i hi hi1
    have he : a p = EulerPacketProfileRecursion.step O p a :=
      profiles_step O primary p hp2
    let H := (joinedSourceProfileWitness P M D hTime τ hτ hτT B primary hprimary p).congr he
    have hc₀ : (a 0).corrector = 0 := by simp only [a,joinedSourceProfiles,profiles_zero]; rfl
    have hB₁ : (a 1).mean = 0 := by simpa only [a,joinedSourceProfiles,profiles_one] using hprimaryMean
    have hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
        inner ℝ (O.normal (t,(x,θ))) ((a i).high (t,(x,θ))) = 0 := by
      intro i _ t x θ
      by_cases hi0 : i = 0
      · subst i
        simp only [a,joinedSourceProfiles,profiles_zero]
        exact inner_zero_right _
      · exact joinedSource_high_tangent_all P M D hTime τ hτ hτT B primary hprimary
          hprimaryTangent i (by omega) t x θ
    have hStep : ProfileBudget H S L.R p :=
      ProfileBudget.joinedStep M D hTime τ hτ hτT B L N W LM WM C BC rfl rfl rfl hRc hcost S
        hp2 G hG hc₀ hB₁ hA (α*meanScale S.H0 p) (S.gradeFactor_pos α hα p)
        (S.high_timeProfile_eq hTime L.fullProfile α hgrowth p) H
    exact hStep.of_profile_eq M.T_pos _ he.symm

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform recursive packet bounds with the literal primary initialization discharged. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketTimeProfile EulerParameterWordGevrey

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

def initializedProfiles : ℕ → Profile :=
  joinedSourceProfiles period M D τ hτ hτT B
    (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs))

def initializedProfileWitness (p : ℕ) :
    ProfileRegularity period M.T M.T_pos.le D.support (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α p) :=
  joinedSourceProfileWitness period M D hTime τ hτ hτT B
    (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs)) p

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

include H NB W LM WM BC hRc hcost hδ1 hα hR WP hgrowth

theorem initialized_profile_budgets (p : ℕ) (hp : 1 ≤ p) :
    ProfileBudget (initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α p) S L.R p :=
  joinedSource_profile_budgets period M D hTime τ hτ hτT B L NB W LM WM BC hRc hcost S α hα hgrowth
    (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimary_budget M D hTime τ hτ hτT B L H NB δ hδ hδ1 ξ hs α hα hR WP S hgrowth)
    rfl (joinedTerminalPrimary_tangent period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs)) p hp

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! Classical spatial slices and true within-time derivatives of the joined recursive family. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)

include hT hprimary in
theorem joinedSource_high_slice (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) M.T)
      (joinedSourceProfiles P M D τ hτ hτT B primary p).high (t,(x,θ)) := by
  let W := joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary p
  exact W.high.sliceDifferentiable W.highDerivative M.T_pos.le W.high_time t x θ

include hT hprimary in
theorem joinedSource_mean_slice (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) M.T)
      (joinedSourceProfiles P M D τ hτ hτT B primary p).mean (t,(x,θ)) := by
  let W := joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary p
  exact W.mean.sliceDifferentiable W.meanDerivative M.T_pos.le W.mean_time t x θ

include hT hprimary in
theorem joinedSource_corrector_slice (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    SliceDifferentiable (Icc (0 : ℝ) M.T)
      (joinedSourceProfiles P M D τ hτ hτT B primary p).corrector (t,(x,θ)) := by
  let W := joinedSourceProfileWitness P M D hT τ hτ hτT B primary hprimary p
  exact W.corrector.sliceDifferentiable W.correctorDerivative M.T_pos.le W.corrector_time t x θ

include hT hprimary in
theorem joinedSource_highPressure_smooth_all
    (hπ : ∀ t : Icc (0 : ℝ) M.T, ContDiff ℝ ∞ (fun y : Space × ℝ => primary.highPressure (t,y)))
    (p : ℕ) (t : Icc (0 : ℝ) M.T) :
    ContDiff ℝ ∞ (fun y : Space × ℝ =>
      (joinedSourceProfiles P M D τ hτ hτT B primary p).highPressure (t,y)) := by
  by_cases hp0 : p = 0
  · subst p
    simp only [joinedSourceProfiles,profiles_zero]
    change ContDiff ℝ ∞ (fun _ : Space × ℝ => (0 : ℝ))
    exact contDiff_const
  by_cases hp1 : p = 1
  · subst p
    simpa only [joinedSourceProfiles,profiles_one] using hπ t
  exact joinedSource_highPressure_smooth P M D hT τ hτ hτT B primary hprimary p (by omega) t

include hT hprimary in
theorem joinedSource_meanPressure_smooth_all (hm : primary.meanPressure = 0)
    (p : ℕ) (t : Icc (0 : ℝ) M.T) :
    ContDiff ℝ ∞ (fun y : Space × ℝ =>
      (joinedSourceProfiles P M D τ hτ hτT B primary p).meanPressure (t,y)) := by
  by_cases hp0 : p = 0
  · subst p
    simp only [joinedSourceProfiles,profiles_zero]
    change ContDiff ℝ ∞ (fun _ : Space × ℝ => (0 : ℝ))
    exact contDiff_const
  by_cases hp1 : p = 1
  · subst p
    simp only [joinedSourceProfiles,profiles_one,hm,Pi.zero_apply]
    exact contDiff_const
  exact joinedSource_meanPressure_smooth P M D hT τ hτ hτT B primary hprimary p (by omega) t

include hT hprimary in
theorem joinedSource_meanPressure_angle_all (hm : primary.meanPressure = 0)
    (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    (pressureJet (joinedSourceProfiles P M D τ hτ hτT B primary p).meanPressure (t,(x,θ))).2
      angleDirection = 0 := by
  by_cases hp0 : p = 0
  · subst p
    simp only [joinedSourceProfiles,profiles_zero]
    change (pressureJet (0 : ScalarField) (t,(x,θ))).2 angleDirection = 0
    rw [pressureJet_zero]
    rfl
  by_cases hp1 : p = 1
  · subst p
    simp only [joinedSourceProfiles,profiles_one,hm]
    rw [pressureJet_zero]
    rfl
  exact joinedSource_meanPressure_angle P M D hT τ hτ hτT B primary hprimary p (by omega) t x θ

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal residual of the generated finite packet contains only the uncancelled tail. -/

noncomputable section

namespace EulerPacketProfileRecursion

open EulerSmoothLimit EulerPacketPointJets EulerFiniteGrades InnerProductSpace Finset

/-- The generated profiles satisfy the actual closed-interval residual identity
when their two concrete linear solves satisfy their defining equations. -/
theorem recursive_residual_tail (O : Operators) (A : VectorField) (π : ScalarField)
    (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) (hκ : κ ≠ 0) (z : Domain)
    (hs : UniqueDiffWithinAt ℝ O.interval z.1)
    (hA : ∀ i, SliceDifferentiable O.interval (profiles O (primaryProfile O A π) i).high z)
    (hB : ∀ i, SliceDifferentiable O.interval (profiles O (primaryProfile O A π) i).mean z)
    (hC : ∀ i, SliceDifferentiable O.interval (profiles O (primaryProfile O A π) i).corrector z)
    (hq : ∀ i, DifferentiableAt ℝ
      (fun y => (profiles O (primaryProfile O A π) i).meanPressure (z.1,y)) z.2)
    (hπ : ∀ i, DifferentiableAt ℝ
      (fun y => (profiles O (primaryProfile O A π) i).highPressure (z.1,y)) z.2)
    (hqθ : ∀ i ≤ N, fastPressure (O.normal z)
      (pressureJet (profiles O (primaryProfile O A π) i).meanPressure z)=0)
    (htan : ⟪O.normal z,A z⟫_ℝ=0)
    (hprimary : linearPart (O.strain z) (slicedJet O.interval A z)+
      fastPressure (O.normal z) (pressureJet π z)=0)
    (hhigh : ∀ p, 2 ≤ p → p ≤ N →
      ⟪O.normal z,(profiles O (primaryProfile O A π) p).high z⟫_ℝ=0)
    (hmeanEquation : ∀ p, 2 ≤ p → p ≤ N →
      linearPart (O.strain z) (slicedJet O.interval (profiles O (primaryProfile O A π) p).mean z)+
      slowPressure (O.inverseFrame z) (pressureJet (profiles O (primaryProfile O A π) p).meanPressure z)=
        meanForce O p (profiles O (primaryProfile O A π)) z)
    (hhighEquation : ∀ p, 2 ≤ p → p ≤ N →
      linearPart (O.strain z) (slicedJet O.interval (profiles O (primaryProfile O A π) p).high z)+
      fastPressure (O.normal z) (pressureJet (profiles O (primaryProfile O A π) p).highPressure z)=
        highForce O p (profiles O (primaryProfile O A π)) z) :
    slicedMomentumResidual O.interval κ (O.inverseFrame z) (O.strain z) (O.normal z)
      (fieldSum (N+1) κ (assembledVelocity N (profiles O (primaryProfile O A π))))
      (fieldSum (N+1) κ (assembledPressure N (profiles O (primaryProfile O A π)))) z=
      ∑ n ∈ Ico (N+1) (2*N+3), κ^n • recursiveGrade O N (profiles O (primaryProfile O A π)) z n := by
  let a := profiles O (primaryProfile O A π)
  have hv : ∀ i, SliceDifferentiable O.interval (assembledVelocity N a i) z :=
    fun i => sliceDifferentiable_assemble O.interval N i _ _ z
      (fun j _ => (hA j).add (hB j)) (fun j _ => hC j)
  have hp : ∀ i, DifferentiableAt ℝ (fun y => assembledPressure N a i (z.1,y)) z.2 :=
    fun i => spatialDifferentiable_assemble N i _ _ z (fun j _ => hq j) (fun j _ => hπ j)
  have hu0 : slicedJet O.interval (assembledVelocity N a 0) z=0 := by
    rw [slicedJet_assembledVelocity O N a z hA hB hC]
    exact assembledJets_zero O N a (profiles_zero O _) z
  have hp0 : fastPressure (O.normal z) (pressureJet (assembledPressure N a 0) z)=0 := by
    rw [pressureJet_assembledPressure N a z hq hπ, pressureJets_zero N a (profiles_zero O _) z,
      map_zero]
  have hc : ∀ n ≤ N,
      slicedMomentumGrade O.interval (N+1) (O.inverseFrame z) (O.strain z) (O.normal z)
        (assembledVelocity N a) (assembledPressure N a) z n=0 := by
    intro n hn
    rw [recursiveGrade_eq_actual O N a z hA hB hC hq hπ]
    by_cases hn0 : n=0
    · subst n
      exact recursiveGrade_zero O _ N z hqθ
    by_cases hn1 : n=1
    · subst n
      exact recursiveGrade_one O A π N hN z hqθ htan hprimary
    · have hn2 : 2 ≤ n := by omega
      exact recursiveGrade_eq_zero O _ rfl N n hn2 hn z htan (hhigh n hn2 hn) hqθ
        (hmeanEquation n hn2 hn) (hhighEquation n hn2 hn)
  have h := slicedMomentum_fieldSum_tail O.interval N κ hκ (O.inverseFrame z) (O.strain z)
    (O.normal z) (assembledVelocity N a) (assembledPressure N a) z hs
    (fun i _ => (hv i).1) (fun i _ => (hv i).2) (fun i _ => hp i) hu0 hp0 hc
  rw [h]
  apply sum_congr rfl
  intro n _
  rw [recursiveGrade_eq_actual O N a z hA hB hC hq hπ]

end EulerPacketProfileRecursion
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The actual finite packet built by the complete joined inverse has precisely
the uncancelled tail.  The primary field and its homogeneous equation are
inputs; every nonprimary regularity and equation is discharged by construction.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (A : VectorField) (π : ScalarField)

abbrev joinedPrimaryProfiles : ℕ → Profile :=
  joinedSourceProfiles P M D τ hτ hτT B
    (primaryProfile (joinedSourceOperators P M D τ hτ hτT B) A π)

include hT in
theorem joinedSource_residual_tail
    (hprimary : ProfileRegularity P M.T M.T_pos.le D.support
      (primaryProfile (joinedSourceOperators P M D τ hτ hτT B) A π))
    (hπ : ∀ t : Icc (0 : ℝ) M.T, ContDiff ℝ ∞ (fun y : Space × ℝ => π (t,y)))
    (htan : ∀ (t : Icc (0 : ℝ) M.T) x θ, inner ℝ (D.normalField (t,(x,θ))) (A (t,(x,θ))) = 0)
    (hprimaryEquation : ∀ (t : Icc (0 : ℝ) M.T) x θ,
      linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) M.T) A (t,(x,θ))) +
        fastPressure (D.normalField (t,(x,θ))) (pressureJet π (t,(x,θ))) = 0)
    (Cagree : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) (hκ : κ ≠ 0)
    (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    slicedMomentumResidual (Icc (0 : ℝ) M.T) κ
        ((joinedSourceOperators P M D τ hτ hτT B).inverseFrame (t,(x,θ)))
        ((joinedSourceOperators P M D τ hτ hτT B).strain (t,(x,θ)))
        ((joinedSourceOperators P M D τ hτ hτT B).normal (t,(x,θ)))
        (fieldSum (N+1) κ (assembledVelocity N (joinedPrimaryProfiles P M D τ hτ hτT B A π)))
        (fieldSum (N+1) κ (assembledPressure N (joinedPrimaryProfiles P M D τ hτ hτT B A π))) (t,(x,θ)) =
      ∑ n ∈ Ico (N+1) (2*N+3), κ^n •
        recursiveGrade (joinedSourceOperators P M D τ hτ hτT B) N
          (joinedPrimaryProfiles P M D τ hτ hτT B A π) (t,(x,θ)) n := by
  apply recursive_residual_tail (joinedSourceOperators P M D τ hτ hτT B) A π N hN κ hκ (t,(x,θ))
  · exact (uniqueDiffOn_Icc M.T_pos) _ t.property
  · intro p
    exact joinedSource_high_slice P M D hT τ hτ hτT B _ hprimary p t x θ
  · intro p
    exact joinedSource_mean_slice P M D hT τ hτ hτT B _ hprimary p t x θ
  · intro p
    exact joinedSource_corrector_slice P M D hT τ hτ hτT B _ hprimary p t x θ
  · intro p
    exact (joinedSource_meanPressure_smooth_all P M D hT τ hτ hτT B _ hprimary rfl p t).differentiable
      (by simp) (x,θ)
  · intro p
    exact (joinedSource_highPressure_smooth_all P M D hT τ hτ hτT B _ hprimary hπ p t).differentiable
      (by simp) (x,θ)
  · intro p _
    change (pressureJet (joinedPrimaryProfiles P M D τ hτ hτT B A π p).meanPressure (t,(x,θ))).2
      angleDirection • ((joinedSourceOperators P M D τ hτ hτT B).normal (t,(x,θ))) = (0 : Space)
    rw [joinedSource_meanPressure_angle_all P M D hT τ hτ hτT B _ hprimary rfl p t x θ,zero_smul]
  · exact htan t x θ
  · exact hprimaryEquation t x θ
  · intro p hp _
    exact joinedSource_high_tangent P M D hT τ hτ hτT B _ hprimary p hp t x θ
  · intro p hp _
    exact joinedSource_mean_equation P M D hT τ hτ hτT B _ hprimary Cagree p hp t x θ
  · intro p hp _
    exact joinedSource_high_equation P M D hT τ hτ hτT B _ hprimary p hp t x θ

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal initialized finite packet has a genuine pressure-gradient
Field in the closed lifted gradient space.  Both the mean and oscillatory
pieces come from the actual source inverses. -/

noncomputable section

namespace EulerTransversePacketPrimary

open Set EulerSmoothLimit EulerTransversePacketProvider EulerPacketPressure

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)

def pressureGradientWitness (κ : ℝ) (m : Space) :
    GradientWitness P D.T κ m (scalar τ hτ hτT B Y) :=
  GradientWitness.compact (scalar τ hτ hτT B Y)
    (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
    (scalar_eq_pointField τ hτ hτT B Y) D.support D.support_compact
    (fun t => scalar_zero_outside τ hτ hτT B Y t)

end EulerTransversePacketPrimary

namespace EulerTransversePacketJoin

open Set EulerSmoothLimit EulerTransversePacketProvider EulerPacketPressure
  EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

def pressureGradientWitness (κ : ℝ) (m : Space) :
    GradientWitness P D.T κ m (scalar τ hτ hτT B G) :=
  GradientWitness.compact (scalar τ hτ hτT B G)
    (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (scalar_eq_pointField τ hτ hτT B G) D.support D.support_compact
    (scalar_zero_outside τ hτ hτT B G)

end EulerTransversePacketJoin

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion EulerPacketPressure

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hTime : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)
  (κ : ℝ) (m : Space)

def joinedSource_highPressureWitness_step (p : ℕ) (hp : 2 ≤ p) :
    GradientWitness P M.T κ m
      (joinedSourceProfiles P M D τ hτ hτT B primary p).highPressure := by
  let h : Nonempty (EulerTransversePacketProvider.Forcing P D
      (highForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary))) :=
    ⟨joinedSource_highForcing P M D hTime τ hτ hτT B primary hprimary p hp⟩
  have he : joinedSourceProfiles P M D τ hτ hτT B primary p =
      step (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary) := profiles_step _ _ p hp
  rw [he]
  change GradientWitness P M.T κ m (EulerTransversePacketJoin.highSolve
    (P := P) τ hτ hτT B _).2
  rw [EulerTransversePacketJoin.highSolve_of_admissible τ hτ hτT B h]
  exact (EulerTransversePacketJoin.pressureGradientWitness τ hτ hτT B
    (Classical.choice h) κ m).changeTime hTime.symm

def joinedSource_meanPressureWitness_step (p : ℕ) (hp : 2 ≤ p) :
    GradientWitness P M.T κ m
      (joinedSourceProfiles P M D τ hτ hτT B primary p).meanPressure := by
  let h : Nonempty (EulerMeanPacketProvider.Forcing M
      (meanForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary))) :=
    ⟨joinedSource_meanForcing P M D hTime τ hτ hτT B primary hprimary p hp⟩
  have he : joinedSourceProfiles P M D τ hτ hτT B primary p =
      step (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary) := profiles_step _ _ p hp
  rw [he]
  change GradientWitness P M.T κ m (EulerMeanPacketProvider.meanSolve M _).2
  rw [EulerMeanPacketProvider.meanSolve_of_admissible M _ h]
  exact (Classical.choice h).pressureGradientWitness P κ m

def joinedSource_highPressureWitness
    (hπ : GradientWitness P M.T κ m primary.highPressure) (p : ℕ) :
    GradientWitness P M.T κ m
      (joinedSourceProfiles P M D τ hτ hτT B primary p).highPressure := by
  by_cases hp0 : p = 0
  · subst p
    simp only [joinedSourceProfiles,profiles_zero]
    exact GradientWitness.zero P M.T κ m
  by_cases hp1 : p = 1
  · subst p
    simpa only [joinedSourceProfiles,profiles_one] using hπ
  exact joinedSource_highPressureWitness_step P M D hTime τ hτ hτT B
    primary hprimary κ m p (by omega)

def joinedSource_meanPressureWitness
    (hq : GradientWitness P M.T κ m primary.meanPressure) (p : ℕ) :
    GradientWitness P M.T κ m
      (joinedSourceProfiles P M D τ hτ hτT B primary p).meanPressure := by
  by_cases hp0 : p = 0
  · subst p
    simp only [joinedSourceProfiles,profiles_zero]
    exact GradientWitness.zero P M.T κ m
  by_cases hp1 : p = 1
  · subst p
    simpa only [joinedSourceProfiles,profiles_one] using hq
  exact joinedSource_meanPressureWitness_step P M D hTime τ hτ hτT B
    primary hprimary κ m p (by omega)

def joinedPressureWitness
    (hq : GradientWitness P M.T κ m primary.meanPressure)
    (hπ : GradientWitness P M.T κ m primary.highPressure) (N : ℕ) (r : ℝ) :
    GradientWitness P M.T κ m (fieldSum (N+1) r (assembledPressure N
      (joinedSourceProfiles P M D τ hτ hτT B primary))) :=
  GradientWitness.evaluateFamily (N+1) r _ (GradientWitness.assembleFamily N _ _
    (fun i _ => joinedSource_meanPressureWitness P M D hTime τ hτ hτT B
      primary hprimary κ m hq i)
    (fun i _ => joinedSource_highPressureWitness P M D hTime τ hτ hτT B
      primary hprimary κ m hπ i))

end EulerPacketCylinderField

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketPointJets
  EulerPacketPressure EulerPacketCoordinates EulerLiftedGradientSpace

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

def initializedPressure (N : ℕ) (κ : ℝ) : ScalarField :=
  fieldSum (N+1) κ (assembledPressure N (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α))

/-- Every pressure component is supplied by its actual inverse, including the
literal compact terminal primary at grade one. -/
def initializedPressureWitness (N : ℕ) (κ : ℝ) :
    GradientWitness period M.T κ D.m₀ (initializedPressure M D τ hτ hτT B δ hδ ξ hs α N κ) :=
  joinedPressureWitness period M D hTime τ hτ hτT B
    (joinedTerminalPrimary period M D τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B (initialData D δ hδ (α • ξ) hs))
    κ D.m₀ (GradientWitness.zero period M.T κ D.m₀)
    ((EulerTransversePacketPrimary.pressureGradientWitness τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs) κ D.m₀).changeTime hTime.symm) N κ

/-- The actual pressure-gradient input Pa for the normalized coordinate
equation. The factor k² is the same as in the literal residual identity. -/
def initializedCoordinatePressureField (N : ℕ) (k : ℝ) (hk : k ≠ 0) :
    Field period D.T (coordinatePressure D k
      (initializedPressure M D τ hτ hτT B δ hδ ξ hs α N k⁻¹)) :=
  pressureField D k hk
    ((initializedPressureWitness M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹).changeTime hTime)

theorem initializedCoordinatePressureField_mem (N : ℕ) (k : ℝ) (hk : k ≠ 0)
    (t : Icc (0 : ℝ) D.T) :
    (initializedCoordinatePressureField M D hTime τ hτ hτT B δ hδ ξ hs α N k hk).path t ∈
      gradientSpace period k⁻¹ D.m₀ :=
  pressureField_mem D k hk _ t

end EulerPacketTerminalDatum
end
end EulerChunkUnit


