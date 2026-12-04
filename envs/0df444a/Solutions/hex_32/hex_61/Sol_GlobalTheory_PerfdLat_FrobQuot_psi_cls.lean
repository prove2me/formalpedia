-- Prove2me | solution 1 for GlobalTheory.PerfdLat.FrobQuot.psi_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:26:46.11351+00:00
-- url     : https://prove2.me/submissions/223f03d1-af72-43fe-bded-d4cc8c02d52c

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd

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
variable (D c)
variable {D c}
variable (D c)
namespace GlobalTheory.PerfdLat.FrobQuot
theorem _root_.solution {r : ℕ} {x : H D c (r + 1)} {y : H D c r} {k : Fin G.height → Ainf p S.R}
    (h : Rel r k (x : Fin G.height → S.R) y) : psi D c r (cls D c (r + 1) x) = cls D c r y := by
  obtain ⟨k0, hk0⟩ := rel_val D c r (rep D c (r + 1) (cls D c (r + 1) x))
  exact cls_eq_of_rel hk0 h (cls_rep D c (r + 1) _)
end GlobalTheory.PerfdLat.FrobQuot
