-- Prove2me | Definitions.hex_f0.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_PlainIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_PlainIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:51:13.680478+00:00
-- url     : https://prove2.me/theorems/f0af8a81-ed1b-5f41-bc32-3d1b0c99f9f2
-- title:
--   Plain Iff
-- statement:
--   Definitions and structural lemmas for Plain Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/PlainIff.lean

import Definitions.hex_45.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_Bridge
import Definitions.hex_40.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_PolFacts
import Definitions.hex_fd.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_SuppFacts
import Definitions.hex_51.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlainTorExistsChars
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
section Loc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Loc
end UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter


