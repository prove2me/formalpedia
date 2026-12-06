-- Prove2me | Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWConjApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWConjApply
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:52:33.283582+00:00
-- url     : https://prove2.me/theorems/ad9060c7-85bb-5bd3-bc30-c3b627a45d00
-- title:
--   Long WConj Apply
-- statement:
--   Definitions and structural lemmas for Long WConj Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LongWConjApply.lean

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeviProj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
namespace GlobalTheory.WhitHered
variable {N c : ℕ} (m : Fin c → ℕ) (hN : ∑ a, m a = N)
theorem sum_rev_eq (hN : ∑ a, m a = N) : ∑ b, m (Fin.revPerm b) = N := by
  rw [← hN]
  exact Equiv.sum_comp Fin.revPerm m
def revPlace : Fin N ≃ Fin N :=
  (stdBlocks (fun b => m (Fin.revPerm b)) (sum_rev_eq m hN)).symm.trans
    ((Equiv.sigmaCongrLeft (β := fun a => Fin (m a)) Fin.revPerm).trans (stdBlocks m hN))
variable (k : Type) [Field k]
def longW : GL (Fin N) k := (Matrix.permMatrixHom (R := k)).toHomUnits (revPlace m hN)
end GlobalTheory.WhitHered
end


