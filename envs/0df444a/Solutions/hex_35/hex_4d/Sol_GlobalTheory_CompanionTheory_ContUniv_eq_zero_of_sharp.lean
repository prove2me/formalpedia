-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.eq_zero_of_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:08:53.517489+00:00
-- url     : https://prove2.me/submissions/199edc88-d2ed-4794-9a84-e1bae77ea933

import Mathlib
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_27.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRoot
import Theorems.hex_af.hex_07.Thm_CrystallineSemistableComparison_RL_idem_au
import Theorems.hex_2d.hex_e0.Thm_GlobalTheory_CompanionTheory_ContUniv_Tends_unique
import Theorems.hex_2a.hex_2d.Thm_GlobalTheory_CompanionTheory_ContUniv_sharp_zero
import Theorems.hex_61.hex_cc.Thm_GlobalTheory_CompanionTheory_RootsLC_sharp_zero
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution (t : PAlg l) {e : t.A} (he : IsIdempotentElem e) (h : t.sharp e = 0) :
    e = 0 :=
  (RL.idem_au t 0 IsIdempotentElem.zero).unique ⟨he, h⟩ ⟨IsIdempotentElem.zero, sharp_zero t⟩
end GlobalTheory.CompanionTheory.ContUniv
