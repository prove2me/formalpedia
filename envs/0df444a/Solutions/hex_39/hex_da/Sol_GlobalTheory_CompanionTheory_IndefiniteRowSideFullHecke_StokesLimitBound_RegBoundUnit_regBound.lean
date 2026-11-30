-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound.RegBoundUnit.regBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:57:08.880958+00:00
-- url     : https://prove2.me/submissions/39d122df-35ca-49fd-b89c-e73ea611d724

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_ee.hex_8f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_StokesLimitBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} (H : HodgeData D)
  {O abelian₂ : Type} [CommRing O] [AddCommGroup abelian₂] [Module O abelian₂] (Cd : CuspData D O abelian₂)
  {M : XModel D} (S : LogLogRegularisationSetting M D.Xo (muLine H)) (S' : BoundedRegularisationSetting M D.Xo H.aMu (cuspCorr H Cd))
namespace GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound
namespace RegBoundUnit
theorem _root_.solution {B : ℕ} {a : ℝ} (h : RegBoundUnit H Cd S' B a) : RegBound H Cd S' B a := by
  intro p q hp hpq
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact h p q hp hpq t ht.1 ht.2
end RegBoundUnit
end GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound
