-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.Mv_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:26:54.035615+00:00
-- url     : https://prove2.me/submissions/ce9c33e2-e5cf-4ff4-b499-8065d1e537ca

import Mathlib
import Definitions.hex_3d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipTool
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Theorems.hex_f6.hex_6b.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__mul_2d583111494c
import Theorems.hex_f9.hex_8e.Thm_Formalism_L2_SG_Pf_UnipB_Mv_mul
import Theorems.hex_b2.hex_7b.Thm_Formalism_L2_SG_Pf_UnipB_Mv_one
import Theorems.hex_32.hex_4a.Thm_Formalism_L2_SG_Pf_UnipB_Mv_unitary
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D)
variable (u : D.what₂.Word)
variable (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution (s : X.B.I.Ginf) : Mv X v s⁻¹ = sharp (JBv X v) (JBv' X v) (Mv X v s) := by
  have h1 : Mv X v s * Mv X v s⁻¹ = 1 := by
    rw [← Mv_mul, mul_inv_cancel, Mv_one]
  have h2 : sharp (JBv X v) (JBv' X v) (Mv X v s) * Mv X v s = 1 := by
    rw [sharp, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (JBv X v), Mv_unitary, JBv'_mul]
  calc Mv X v s⁻¹ = (sharp (JBv X v) (JBv' X v) (Mv X v s) * Mv X v s) * Mv X v s⁻¹ := by
        rw [h2, Matrix.one_mul]
    _ = sharp (JBv X v) (JBv' X v) (Mv X v s) := by
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]
end Formalism.L2.SG.Pf.UnipB
