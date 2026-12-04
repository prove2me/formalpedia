-- Prove2me | Definitions.hex_f1.hex_fc.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_HasInfCharOfIsRegAlg
-- name    : Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_HasInfCharOfIsRegAlg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:33:38.200403+00:00
-- url     : https://prove2.me/theorems/f1fcd4e3-a96d-580b-9c15-48670726bc79
-- title:
--   Has Inf Char Of Is Reg Alg
-- statement:
--   Definitions and structural lemmas for Has Inf Char Of Is Reg Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/HasInfCharOfIsRegAlg.lean

import Mathlib
import Definitions.hex_4b.hex_32.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_RegularAlgebraicPurity
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
import Definitions.hex_6a.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEqMulMultOfUnits
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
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
open NumberField IsDedekindDomain Topology Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
namespace GlobalTheory.CompanionTheory.Published.Rd.PurityModel
def finUnit {E : Type} [Field E] [NumberField E] : (𝓞 E)ˣ →* (Af E)ˣ :=
  Units.map ((algebraMap E (Af E)).comp (algebraMap (𝓞 E) E)).toMonoidHom
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
def infUnit : (𝓞 E)ˣ →* (Cinf E)ˣ :=
  Units.map ((pInf E).comp ((algebraMap E (Ad E)).comp (algebraMap (𝓞 E) E))).toMonoidHom
end GlobalTheory.CompanionTheory.Published.Rd.PurityModel
end


