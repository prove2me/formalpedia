-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.ColumnFamilies.ql_lapM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T09:58:35.083117+00:00
-- url     : https://prove2.me/submissions/a85aa669-8384-4951-88b7-ba96469f8802

import Definitions.hex_61.hex_66.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QsMnTranspose
import Definitions.hex_86.hex_d2.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_LaplaceExpansionColumn
import Theorems.hex_f0.hex_d1.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_ql_sum_w
import Theorems.hex_9b.hex_e4.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_ql_lap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {n : ℕ}
variable {R : Type*} [CommRing R]
variable (g : Matrix (Fin n) (Fin n) R)
namespace Formalism.InvariantFactorPaths.ColumnFamilies
theorem _root_.solution (A K I : Finset (Fin n)) :
    ∑ A', ∑ K', qs_mn g A' A * qs_mn g K' K * ql_w R A' K' I = ∑ I', qs_mn g I I' * ql_w R A K I' := by
  rw [ql_lap, ql_sum_w A K (fun I' => qs_mn g I I')]
end Formalism.InvariantFactorPaths.ColumnFamilies
