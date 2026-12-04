-- Prove2me | solution 1 for GlobalTheory.PerfdLat.FrobQuot.Rel.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:13.947577+00:00
-- url     : https://prove2.me/submissions/affee5bc-8c9d-4841-8dd2-1f8cc3ee542f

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
namespace GlobalTheory.PerfdLat.FrobQuot
namespace Rel
theorem _root_.solution {r n : ℕ} {k : Fin n → Ainf p S.R} {x y : Fin n → S.R} (h : Rel r k x y) (a : Ainf p S.R) :
    Rel r (a • k) (fontaineTheta S.R p a • x) (fontaineTheta S.R p (frobenius a) • y) :=
  ⟨by rw [map_smulₛₗ, smul_comm, h.1, smul_comm], by rw [map_smulₛₗ, map_smulₛₗ, smul_comm, h.2, smul_comm]⟩
end Rel
end GlobalTheory.PerfdLat.FrobQuot
