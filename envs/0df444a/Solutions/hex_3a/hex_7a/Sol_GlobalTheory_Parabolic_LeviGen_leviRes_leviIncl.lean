-- Prove2me | solution 1 for GlobalTheory.Parabolic.LeviGen.leviRes_leviIncl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:19:13.434109+00:00
-- url     : https://prove2.me/submissions/a180940a-d2a5-4dcf-9bbe-4724c87e38fc

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_68.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviGeneratedCommutingBlockGL
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_Parabolic_LeviGen_leviIncl_val
import Theorems.hex_b9.hex_60.Thm_GlobalTheory_Parabolic_LeviGen_leviRes_apply
import Theorems.hex_64.hex_32.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockProductIsomorphism_extendMat_in


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Parabolic GlobalTheory.Parabolic.LeviGen
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism Matrix
variable {F : Type} [Field F] {r d d' : ℕ}
namespace GlobalTheory.Parabolic.LeviGen
theorem _root_.solution (b : Fin r → ℕ) (c : ℕ) (h : (block b c).card = d) (g : GL (Fin d) F) :
    leviRes F b c h (leviIncl F b c h g) = g := by
  refine Units.ext (Matrix.ext fun a a' => ?_)
  rw [leviRes_apply, leviIncl_val, extendMat_in]
end GlobalTheory.Parabolic.LeviGen
