-- Prove2me | solution 1 for GlobalTheory.PerfdLat.LieTwist.mem_H_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:30.597184+00:00
-- url     : https://prove2.me/submissions/918a7eec-7ed8-46fa-8ee8-4c7d425038d5

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
import Theorems.hex_db.hex_db.Thm_GlobalTheory_PerfdLat_H_eq_map_thetaK
import Theorems.hex_97.hex_5c.Thm_GlobalTheory_PerfdLat_thetaK_eq_range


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
open CategoryTheory WittVector TensorProduct GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LieTwist
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat.LieTwist
theorem _root_.solution (n : ℕ) {v : S.R} (hv : zeta S.ε 1 - 1 = (zeta S.ε (n + 1) - 1) * v) (x : Fin G.height → S.R) :
    x ∈ H D c n ↔ ∃ m, v • red D c (n + 1) m = x := by
  rw [H_eq_map_thetaK D c n hv, thetaK_eq_range]
  exact ⟨fun ⟨_, ⟨m, rfl⟩, h⟩ => ⟨m, h⟩, fun ⟨m, h⟩ => ⟨_, ⟨m, rfl⟩, h⟩⟩
end GlobalTheory.PerfdLat.LieTwist
