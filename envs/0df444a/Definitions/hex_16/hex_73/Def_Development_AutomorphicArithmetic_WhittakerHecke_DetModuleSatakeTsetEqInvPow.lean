-- Prove2me | Definitions.hex_16.hex_73.Def_Development_AutomorphicArithmetic_WhittakerHecke_DetModuleSatakeTsetEqInvPow
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_DetModuleSatakeTsetEqInvPow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:48:30.45207+00:00
-- url     : https://prove2.me/theorems/1673ffd2-3d74-500e-8db8-bd27c50a37eb
-- title:
--   Det Module Satake Tset Eq Inv Pow
-- statement:
--   Definitions and structural lemmas for Det Module Satake Tset Eq Inv Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/DetModuleSatakeTsetEqInvPow.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_45.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin GlobalTheory.LFun Formalism.UG Formalism.UG.P
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW
section
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
end


