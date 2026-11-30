-- Prove2me | solution 1 for GlobalTheory.ShinBlock.tlG_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:47:46.359171+00:00
-- url     : https://prove2.me/submissions/458fe7e8-ed08-4d34-9db1-57b0f31b0a03

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLDiagonalBlocks
import Theorems.hex_7c.hex_38.Thm_GlobalTheory_ShinBlock_coe_tlG
import Theorems.hex_9d.hex_54.Thm_GlobalTheory_ShinBlock_gal_val
import Theorems.hex_65.hex_b5.Thm_GlobalTheory_ShinBlock_inPar_gal
import Theorems.hex_7d.hex_6c.Thm_GlobalTheory_ShinBlock_tl_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ShinBlock
open GlobalTheory.Shin
variable {K : Type} [Field K]
namespace GlobalTheory.ShinBlock
theorem _root_.solution {K' : Type} [Field K'] (t : K →+* K') {a b : ℕ} {x : GL (Fin (a + b)) K} (hx : InPar a x) :
    tlG a (gal t (a + b) x) = gal t a (tlG a x) := by
  ext1
  rw [coe_tlG (inPar_gal t hx), gal_val, gal_val, coe_tlG hx, tl_map]
end GlobalTheory.ShinBlock
