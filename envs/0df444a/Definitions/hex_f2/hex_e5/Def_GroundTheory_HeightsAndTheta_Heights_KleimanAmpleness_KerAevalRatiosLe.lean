-- Prove2me | Definitions.hex_f2.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAevalRatiosLe
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAevalRatiosLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T00:21:05.080308+00:00
-- url     : https://prove2.me/theorems/f2e50fd3-0b28-5150-a9f4-59271820f312
-- title:
--   Ker Aeval Ratios Le
-- statement:
--   Definitions and structural lemmas for Ker Aeval Ratios Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/KerAevalRatiosLe.lean

import Mathlib
import Definitions.hex_b0.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherFurther
import Definitions.hex_bc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeBaseComap
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_f9.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XMemMIdealOverIff
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_d7.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartHomog
import Definitions.hex_56.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartLocDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim chartMap chartIdeal chartMonomial)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn)
namespace ModelCurvesDim
section Specialise
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω]
def ratios (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) : (Σ k, ι k) → Ω := fun p => y p / y ⟨p.1, c p.1⟩
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)] in
theorem ratios_mem (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Σ k, ι k) :
    ratios y c p ∈ chartRingOver F y c :=
  Algebra.subset_adjoin ⟨p, rfl⟩
end Specialise
section Key
variable {F : Type} [Field F] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] [Algebra F Ω]
  {L : Type} [Field L] [Algebra F L]
omit [Field L] in
theorem ratios_mem' (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Σ k, ι k) :
    y p / y ⟨p.1, c p.1⟩ ∈ chartRingOver F y c :=
  Algebra.subset_adjoin ⟨p, rfl⟩
end Key
end ModelCurvesDim
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


