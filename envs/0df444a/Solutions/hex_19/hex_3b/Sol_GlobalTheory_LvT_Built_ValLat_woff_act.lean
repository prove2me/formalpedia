-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.woff_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:47.555487+00:00
-- url     : https://prove2.me/submissions/d36b6a1b-0bbc-4cfe-8ace-f97dd0e22a77

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_8f.hex_90.Thm_GlobalTheory_LvT_Built_ValLat_mem_woff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution (w : D.what₂.places.Pl) (g : M.G) (p : M.Pt) (y : M.Val) (hy : y ∈ woff R w p.1) :
    M.act g y ∈ woff R w (g • p).1 := by
  rw [mem_woff] at hy ⊢
  intro h b d e
  have h1 := M.smul_fst g⁻¹ _ _ e
  rw [inv_smul_smul, ← mul_smul] at h1
  have h2 := hy _ b d h1
  rwa [_root_.mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply] at h2
end GlobalTheory.LvT.Built.ValLat
