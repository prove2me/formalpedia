-- Prove2me | Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:21:07.522196+00:00
-- url     : https://prove2.me/theorems/4640534a-105c-546e-9797-b5c48d1a5d4b
-- title:
--   Highest Weight Generated Weights Below
-- statement:
--   Definitions and structural lemmas for Highest Weight Generated Weights Below, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HighestWeightGeneratedWeightsBelow.lean

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
namespace GlobalTheory.RealPar.HwGen
variable {p q : ℕ}
abbrev PosRoot (p q : ℕ) := {r : Ix p q × Ix p q // posC r.1 r.2}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
noncomputable def mono (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (v : V) : List (PosRoot p q) → V
  | [] => v
  | r :: l => act (Eab r.1.2 r.1.1) (mono act v l)
noncomputable def cnt : List (PosRoot p q) → Ix p q → Ix p q → ℕ
  | [], _, _ => 0
  | r :: l, a, b => cnt l a b + if a = r.1.1 ∧ b = r.1.2 then 1 else 0
noncomputable def drop (l : List (PosRoot p q)) (x : Ix p q) : ℝ :=
  ∑ a, ∑ b, (cnt l a b : ℝ) * ((if x = a then 1 else 0) - (if x = b then 1 else 0))
end GlobalTheory.RealPar.HwGen


