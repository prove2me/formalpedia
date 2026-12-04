-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKCRT.mkG_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:40:37.987485+00:00
-- url     : https://prove2.me/submissions/233ca8e5-6dab-4491-857b-753888d8babd

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_61.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZGlueA
import Definitions.hex_54.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKCRT
import Theorems.hex_10.hex_70.Thm_Formalism_L2_SG_Pf_AllRowsKCRT_pm_mv_mem
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_0a.hex_8a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_inv_mul
import Theorems.hex_3a.hex_38.Thm_PIW_AdelClassFin_DictGen_fmat_inv_mul
import Theorems.hex_f0.hex_7f.Thm_PI_WAU_B_fmat_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKCRT
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.L2.SG.Pf.unitaryCongruence
open scoped TensorProduct
variable (I : AutInst)
open LatDictZ.Z5
namespace Formalism.L2.SG.Pf.AllRowsKCRT
theorem _root_.solution {u : I.E ⊗[I.F] Af I.F} (hu : u * u = u) (hσ : Formalism.UG.sigR I.cm.sig (Af I.F) u = u)
    (hI : u ∈ IntAf I.F I.E) {x : I.Gf} (hx : x ∈ I.Kset) : mkG I u hu hσ x ∈ I.Kset := by
  intro y
  show y ∈ I.Lf ↔ pm u (I.fmat x) *ᵥ y ∈ I.Lf
  refine ⟨fun hy => pm_mv_mem I hI hx hy, fun hy => ?_⟩
  have e : pm u (I.fmat x⁻¹) *ᵥ (pm u (I.fmat x) *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, pm_mul hu, fmat_inv_mul, pm_one, Matrix.one_mulVec]
  rw [← e]
  exact pm_mv_mem I hI (K_inv I hx) hy
end Formalism.L2.SG.Pf.AllRowsKCRT
