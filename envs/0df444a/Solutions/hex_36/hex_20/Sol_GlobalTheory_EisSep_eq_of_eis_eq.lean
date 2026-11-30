-- Prove2me | solution 1 for GlobalTheory.EisSep.eq_of_eis_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:11.927219+00:00
-- url     : https://prove2.me/submissions/37a07a9a-8472-4e81-b641-835ec592c813

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEisensteinSlashNeOutsideGamma
import Theorems.hex_5b.hex_e9.Thm_GlobalTheory_EisSep_tendsto_eis
import Theorems.hex_3b.hex_75.Thm_GlobalTheory_EisSep_lim_one
import Theorems.hex_53.hex_25.Thm_GlobalTheory_EisSep_lim_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.EisSep
open EisensteinSeries Complex
namespace GlobalTheory.EisSep
theorem _root_.solution {M : ℕ} (hM : 3 ≤ M) {c : Fin 2 → ZMod M}
    (h : eisensteinSeries c 3 = eisensteinSeries (![0, 1] : Fin 2 → ZMod M) 3) : c = ![0, 1] := by
  by_contra hc
  have h1 := tendsto_eis c
  rw [h] at h1
  exact lim_ne hc ((tendsto_nhds_unique h1 (tendsto_eis _)).trans (lim_one hM))
end GlobalTheory.EisSep
