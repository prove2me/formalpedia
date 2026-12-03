-- Prove2me | solution 1 for GlobalTheory.MemLoc.XiHaus.xi_coeff_zero_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:51:05.859237+00:00
-- url     : https://prove2.me/submissions/4fc27ad1-27a3-41b8-bc10-e24f07e9aeef

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfForallXiPowDvd
import Theorems.hex_1b.hex_f4.Thm_GlobalTheory_MemLoc_XiHaus_xi_coeff_zero
import Theorems.hex_94.hex_f5.Thm_GlobalTheory_MemLoc_XiHaus_root_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.XiHaus
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.XiHaus
theorem _root_.solution {e : Per.Fl l} (he : IsEps e) : (xi e).coeff 0 ≠ 0 := by
  intro h
  have h1 := geom_sum_mul ((frobeniusEquiv (Per.Fl l) l).symm e) l
  rw [← xi_coeff_zero, h, zero_mul, root_pow, eq_comm, sub_eq_zero] at h1
  exact he.2 (by rw [h1, map_one, map_one])
end GlobalTheory.MemLoc.XiHaus
