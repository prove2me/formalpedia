-- Prove2me | Definitions.hex_82.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_WeilElementExists
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_WeilElementExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:08:56.827115+00:00
-- url     : https://prove2.me/theorems/8220bc2c-ea6c-5322-89d0-b2076ecf956d
-- title:
--   Weil Element Exists
-- statement:
--   Definitions and structural lemmas for Weil Element Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/WeilElementExists.lean

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_33.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHcharPrescribedTrivial
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.PRep GlobalTheory.SmGL
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
namespace PositivityTheory.Pf1.CLGD.K
namespace WeilElementExistence
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
end WeilElementExistence
end PositivityTheory.Pf1.CLGD.K
end


