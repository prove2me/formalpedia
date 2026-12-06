-- Prove2me | Definitions.hex_37.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompact
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:55:07.366486+00:00
-- url     : https://prove2.me/theorems/37221a7f-21a7-5f48-8393-40ac28b7cb8f
-- title:
--   Weil Action Unitary Compact
-- statement:
--   Definitions and structural lemmas for Weil Action Unitary Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionUnitaryCompact.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_38.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMem
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartzStatement
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
namespace GlobalTheory.ArchLocality
def intInd {F : Type} [Field F] [NumberField F] (κ : Type) : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ :=
  (Set.pi Set.univ fun _ : κ => (GroundTheory.Global.integralFiniteAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))).indicator 1
end GlobalTheory.ArchLocality


