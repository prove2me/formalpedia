-- Prove2me | Definitions.hex_3f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralTateH2Top
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralTateH2Top
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:20:18.882962+00:00
-- url     : https://prove2.me/theorems/3f947893-e433-56cd-be91-fba88138bc75
-- title:
--   Integral Tate H2 Top
-- statement:
--   Definitions and structural lemmas for Integral Tate H2 Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralTateH2Top.lean

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_26.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundary
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalTwoCocycleOfLocalTateDualityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
noncomputable section
namespace GlobalTheory.IntTateTop
open GlobalTheory.TateTop GlobalTheory.PadicH2Separated
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
end GlobalTheory.IntTateTop
namespace GlobalTheory.IntTateTop
open GlobalTheory.TateTop Formalism.BasicNotions.Loc GlobalTheory.PadicH2Separated
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.IntTateTop
namespace GlobalTheory.IntTateTop
end GlobalTheory.IntTateTop


