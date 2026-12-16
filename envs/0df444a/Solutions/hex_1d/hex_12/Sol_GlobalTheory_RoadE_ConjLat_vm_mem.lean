-- Prove2me | solution 1 for GlobalTheory.RoadE.ConjLat.vm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:23:50.285913+00:00
-- url     : https://prove2.me/submissions/4347ad17-6990-4380-8360-1ea367a73d2f

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Theorems.hex_58.hex_63.Thm_GlobalTheory_RoadE_ConjLat_vm_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.RoadE.ConjLat
theorem _root_.solution {x : Fin 2 → F} (hx : x ∈ stdLat F) (P : Matrix (Fin 2) (Fin 2) ℤ) : vm x P ∈ stdLat F := fun j _ => by
  rw [vm_apply, mul_comm (x 0), mul_comm (x 1), ← zsmul_eq_mul, ← zsmul_eq_mul]
  exact add_mem (zsmul_mem (hx 0 trivial) _) (zsmul_mem (hx 1 trivial) _)
end GlobalTheory.RoadE.ConjLat
