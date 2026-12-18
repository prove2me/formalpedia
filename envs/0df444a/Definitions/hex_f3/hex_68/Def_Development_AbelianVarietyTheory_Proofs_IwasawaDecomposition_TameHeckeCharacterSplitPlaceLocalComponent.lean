-- Prove2me | Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponent
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T22:39:28.442747+00:00
-- url     : https://prove2.me/theorems/f3689c66-a8e5-5759-b25e-307e245445d9
-- title:
--   Tame Hecke Character Split Place Local Component
-- statement:
--   Definitions and structural lemmas for Tame Hecke Character Split Place Local Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharacterSplitPlaceLocalComponent.lean

import Mathlib
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_d2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionRealSubfieldRingEquiv
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoTame
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2
noncomputable section
namespace GlobalTheory.HeckeSplitComp
open ReciprocityTheory.Aut
end GlobalTheory.HeckeSplitComp


