-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppLoc.frd_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:08:43.627626+00:00
-- url     : https://prove2.me/submissions/71a26665-c1f2-4e75-bcf4-4ae89abae508

import Mathlib
import Definitions.hex_07.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocG
import Definitions.hex_83.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocS
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_24.hex_f9.Thm_Formalism_L2_SG_Pf_KppIdx_kind_cases
import Theorems.hex_f9.hex_9e.Thm_Formalism_L2_SG_Pf_KppLoc_dual_frame_anisotropic
import Theorems.hex_70.hex_61.Thm_Formalism_L2_SG_Pf_KppLoc_dual_frame_isotropic
import Theorems.hex_8b.hex_17.Thm_Formalism_L2_SG_Pf_KppLoc_frd_wf
import Theorems.hex_5c.hex_f0.Thm_Formalism_L2_SG_Pf_KppLoc_frd_wt
import Theorems.hex_99.hex_57.Thm_Formalism_L2_SG_Pf_KppLoc_frd_y


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppLoc
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx
  Formalism.L2.SG.Pf.AllRowsKpp
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.KppLoc
theorem _root_.solution (ob : Bool) (j : Fin D.R.r) : frd X ob j ∈ X.B.I.Lf := by
  rcases kind_cases (hrD D) j with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩
  · rw [dual_frame_isotropic]; exact (X.vectorsInLattice.1 a).2
  · cases ob
    · rw [frd_wf]; exact (X.vectorsInLattice.2.2 _).1
    · rw [frd_wt]; exact (X.vectorsInLattice.2.2 _).2
  · rw [dual_frame_anisotropic]; exact neg_mem X.vectorsInLattice.2.1
  · rw [frd_y]; exact (X.vectorsInLattice.1 _).1
end Formalism.L2.SG.Pf.KppLoc
