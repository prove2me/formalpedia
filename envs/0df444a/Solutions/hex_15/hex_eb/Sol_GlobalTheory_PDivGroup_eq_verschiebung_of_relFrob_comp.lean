-- Prove2me | solution 1 for GlobalTheory.PDivGroup.eq_verschiebung_of_relFrob_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:47:55.567325+00:00
-- url     : https://prove2.me/submissions/ac963005-c4aa-4e39-b014-fd97055da2de

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_f3.hex_64.Thm_GlobalTheory_PDivGroup_relFrob_comp_verschiebung
import Theorems.hex_ee.hex_45.Thm_GlobalTheory_PDivGroup_epi_relFrob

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
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
namespace GlobalTheory.PDivGroup
theorem _root_.solution {v : frobTwist h G ⟶ G}
    (e : relFrob h G ≫ v = (p : ℤ_[p]) • 𝟙 G) : v = verschiebung h G :=
  haveI := epi_relFrob h (G := G)
  (cancel_epi _).1 (e.trans (relFrob_comp_verschiebung h G).symm)
end GlobalTheory.PDivGroup
