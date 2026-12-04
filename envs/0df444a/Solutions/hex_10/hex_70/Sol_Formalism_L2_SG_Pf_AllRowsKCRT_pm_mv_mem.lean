-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKCRT.pm_mv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:25:51.444311+00:00
-- url     : https://prove2.me/submissions/cdf9e5f0-3b5b-4709-908d-d8c1662dd7a3

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_61.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZGlueA
import Definitions.hex_54.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKCRT
import Theorems.hex_68.hex_95.Thm_Formalism_L2_SG_Pf_AllRowsKCRT_smul_Lf
import Theorems.hex_90.hex_ce.Thm_Formalism_L2_SG_Pf_BunEx_Unip_smul_Lf
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv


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
theorem _root_.solution {u : I.E ⊗[I.F] Af I.F} (hI : u ∈ IntAf I.F I.E) {x : I.Gf} (hx : x ∈ I.Kset)
    {y : Fin I.n → I.E ⊗[I.F] Af I.F} (hy : y ∈ I.Lf) : pm u (I.fmat x) *ᵥ y ∈ I.Lf := by
  have e : pm u (I.fmat x) *ᵥ y = y + u • ((I.fmat x - 1) *ᵥ y) := by
    rw [pm, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [e]
  exact add_mem hy (smul_Lf I hI (K_sub_mv I hx hy))
end Formalism.L2.SG.Pf.AllRowsKCRT
