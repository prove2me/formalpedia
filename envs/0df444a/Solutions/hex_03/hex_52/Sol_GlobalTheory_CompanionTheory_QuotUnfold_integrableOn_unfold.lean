-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotUnfold.integrableOn_unfold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:51:00.37495+00:00
-- url     : https://prove2.me/submissions/ffe6bacd-ea05-43b4-ab68-ab0bdea9458f

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Γ Γ₀ : Subgroup G} [Countable Γ] [DiscreteTopology Γ₀]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ] {Fd : Set G} {F : G → ℂ}
namespace GlobalTheory.CompanionTheory.QuotUnfold
theorem _root_.solution (hF : Measurable F)
    (hint : ∫⁻ x in Fd, ∑' q : Γ ⧸ Γ₀.subgroupOf Γ, ‖F (((q.out : Γ) : G)⁻¹ * x)‖ₑ ∂μ ≠ ∞) :
    IntegrableOn (fun x => ∑' q : Γ ⧸ Γ₀.subgroupOf Γ, F (((q.out : Γ) : G)⁻¹ * x)) Fd μ := by
  haveI : Countable (Γ ⧸ Γ₀.subgroupOf Γ) :=
    Function.Surjective.countable (f := (QuotientGroup.mk : Γ → _)) QuotientGroup.mk_surjective
  refine ⟨AEStronglyMeasurable.tsum fun q =>
    (hF.comp (measurable_const_mul _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm)
    (lt_top_iff_ne_top.2 hint)
end GlobalTheory.CompanionTheory.QuotUnfold
