-- Prove2me | Definitions.hex_ea.hex_e1.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LowInc
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_LowInc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:57:12.777195+00:00
-- url     : https://prove2.me/theorems/eae16613-2f1c-5b64-a3d0-0741440042a3
-- title:
--   Low Inc
-- statement:
--   Definitions and structural lemmas for Low Inc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LowInc.lean

import Mathlib
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilOne
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.RealK GlobalTheory.ThK.StepK
noncomputable section
namespace GlobalTheory.ThK.StepK.Low
variable {R S : ℕ}
def upIx : Ix R S → Ix (R + 1) (S + 1) := Sum.map Fin.succ Fin.succ
variable (R S) in

def lowInc : Matrix (Ix (R + 1) (S + 1)) (Ix R S) ℂ := Matrix.of fun a b => if a = upIx b then 1 else 0
end GlobalTheory.ThK.StepK.Low
end


