-- Prove2me | Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NFunAddOneLtEExpAddCen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NFunAddOneLtEExpAddCen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:13:18.052873+00:00
-- url     : https://prove2.me/theorems/0d89dfb3-13f8-5fae-9b2c-6f0d957cd364
-- title:
--   NFun Add One Lt EExp Add Cen
-- statement:
--   Definitions and structural lemmas for NFun Add One Lt EExp Add Cen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NFunAddOneLtEExpAddCen.lean

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_3c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightExceedsCenterBound
import Definitions.hex_e6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryOfIsAuxiliaryCharacter
import Definitions.hex_91.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlacesOkOfModEqOne
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.ChiGrid Formalism.L2.Host
namespace GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {Lc : LevCh D T} {sc : Consts}
end GlobalTheory.BigTop.Fun
end


