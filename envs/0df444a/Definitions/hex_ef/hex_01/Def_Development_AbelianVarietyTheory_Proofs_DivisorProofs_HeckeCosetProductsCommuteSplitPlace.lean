-- Prove2me | Definitions.hex_ef.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCosetProductsCommuteSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCosetProductsCommuteSplitPlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T11:45:54.781797+00:00
-- url     : https://prove2.me/theorems/ef011c67-adc9-51b8-97f1-c68df9d10b8f
-- title:
--   Hecke Coset Products Commute Split Place
-- statement:
--   Definitions and structural lemmas for Hecke Coset Products Commute Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCosetProductsCommuteSplitPlace.lean

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_d2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalAtPlaceConjProduct
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeckePairCount
end GlobalTheory.HeckePairCount
end


