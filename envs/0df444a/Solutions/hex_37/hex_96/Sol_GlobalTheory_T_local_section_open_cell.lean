-- Prove2me | solution 1 for GlobalTheory.T.local_section_open_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:42:12.773066+00:00
-- url     : https://prove2.me/submissions/09f0dae7-9dbe-404d-9c24-b0b147ec1536

import Mathlib
import Definitions.hex_63.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCell
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_f4.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCellStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_6c.hex_e3.Thm_GlobalTheory_CompanionTheory_BZRes_locSec_wGL
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ} (h : (i + 1) + t = i + t + 1), LocSec (parab k (two (stdSum h))) (Mir k (i + t)) (wGL k h) := by
  first | exact @GlobalTheory.CompanionTheory.BZRes.locSec_wGL | exact GlobalTheory.CompanionTheory.BZRes.locSec_wGL | (intros; apply GlobalTheory.CompanionTheory.BZRes.locSec_wGL <;> assumption)
end _root_.GlobalTheory.T
