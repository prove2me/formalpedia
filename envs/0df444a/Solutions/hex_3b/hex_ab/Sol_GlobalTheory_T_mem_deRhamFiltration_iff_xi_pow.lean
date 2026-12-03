-- Prove2me | solution 1 for GlobalTheory.T.mem_deRhamFiltration_iff_xi_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:24:32.350888+00:00
-- url     : https://prove2.me/submissions/536a4eb4-16a0-4852-9997-a3b9db7a990a

import Mathlib
import Definitions.hex_c7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeRhamFiltrationIffXiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeRhamFiltrationIffXiPowStatement
import Theorems.hex_02.hex_2e.Thm_GlobalTheory_MemLoc_mem_FilD_iff_xi_pow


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ e : Per.Fl l, IsEps e → ∀ (a : ℤ) (x : Per.BdR l), x ∈ Per.FilD l a ↔ ∃ y : Per.BdRp l, x * algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (xi e)) ^ (-a).toNat = algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (xi e) ^ a.toNat * y) := by
  first | exact @GlobalTheory.MemLoc.mem_FilD_iff_xi_pow | exact GlobalTheory.MemLoc.mem_FilD_iff_xi_pow | (intros; apply GlobalTheory.MemLoc.mem_FilD_iff_xi_pow <;> assumption)
end _root_.GlobalTheory.T
