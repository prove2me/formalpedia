-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_KAat_toLE_inv_apply__727864d68f61
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:34:44.194206+00:00
-- url     : https://prove2.me/submissions/8e6e9ba0-38fb-4f18-b1f7-d46a8b118a4c

import Definitions.hex_1e.hex_6b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_PtStep0
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Theorems.hex_cb.hex_f0.Thm_Formalism_MainNotions_G_KAat_toLE_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {N : ℕ}
theorem solution (γ : GL (Fin N) E) (x : Fin N → E) : toLE γ⁻¹ (toLE γ x) = x := by
  rw [toLE_apply, toLE_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
