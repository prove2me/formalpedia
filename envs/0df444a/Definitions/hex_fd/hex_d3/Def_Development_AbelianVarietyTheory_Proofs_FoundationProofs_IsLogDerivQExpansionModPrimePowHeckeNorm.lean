-- Prove2me | Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:42.490998+00:00
-- url     : https://prove2.me/theorems/fdd3b744-0c6d-4dcc-ba21-ccd8715de9ef
-- title:
--   Is Log Deriv QExpansion Mod Prime Pow Hecke Norm
-- statement:
--   Definitions and structural lemmas for Is Log Deriv QExpansion Mod Prime Pow Hecke Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowHeckeNorm.lean

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Theorems.hex_39.hex_24.Thm_GlobalTheory_CyclotomicQExpansion_Api_sub_map_add
import Theorems.hex_64.hex_9c.Thm_GlobalTheory_CyclotomicQExpansion_Api_sub_map_smul
import Theorems.hex_1a.hex_db.Thm_GlobalTheory_CyclotomicQExpansion_sub_mul_and_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
namespace GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
def subHom (j : ℚ) (d : ℕ) [NeZero d] : HahnSeries ℚ Ω →+* HahnSeries ℚ Ω where
  toFun := sub ε 1 j d
  map_one' := (sub_mul_and_one Ω ε 1 j d (one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos d))) 1 1).2
  map_mul' x y := (sub_mul_and_one Ω ε 1 j d (one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos d))) x y).1
  map_add' := Api.sub_map_add 1 j d
  map_zero' := by simpa using Api.sub_map_smul (ε := ε) 1 j d 0 0
end GlobalTheory.NormDl


