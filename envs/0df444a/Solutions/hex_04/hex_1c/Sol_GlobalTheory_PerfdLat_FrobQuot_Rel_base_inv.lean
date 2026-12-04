-- Prove2me | solution 1 for GlobalTheory.PerfdLat.FrobQuot.Rel.base_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:26:36.649422+00:00
-- url     : https://prove2.me/submissions/ace6b0bc-5d0d-4a5f-ad43-db71d8b6a93f

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
import Theorems.hex_a8.hex_4c.Thm_GlobalTheory_PerfdLat_FrobQuot_step_inj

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
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
variable {D c}
namespace GlobalTheory.PerfdLat.FrobQuot
namespace Rel
theorem _root_.solution {r n : ℕ} {k : Fin n → Ainf p S.R} {x y : Fin n → S.R} (h : Rel r k x y) :
    y ∈ GlobalTheory.PerfdLat.base S n → x ∈ GlobalTheory.PerfdLat.base S n := by
  rw [mem_base_iff, mem_base_iff]
  intro hy j
  obtain ⟨w, hw⟩ := hy j
  exact step_inj S r (k j) (x j) (y j) w (congrFun h.1 j) (congrFun h.2 j) hw
end Rel
end GlobalTheory.PerfdLat.FrobQuot
