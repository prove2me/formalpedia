-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.glFibre_dvd_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:52.964832+00:00
-- url     : https://prove2.me/submissions/5d17669c-e405-48f8-aa21-d86a2a196150

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_8c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumGl2FirstColumnUnitSetSuccFibre
import Theorems.hex_66.hex_14.Thm_GlobalTheory_KummerEisensteinGalois_glFibre_val_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KummerEisensteinGalois Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois
namespace GlobalTheory.KummerEisensteinGalois
theorem _root_.solution {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (x : ZMod (p ^ (n + 1))) :
    p ∣ (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x).val ↔ p ∣ x.val := by
  rw [glFibre_val_map, Nat.dvd_mod_iff (dvd_pow_self p (by omega))]
end GlobalTheory.KummerEisensteinGalois
