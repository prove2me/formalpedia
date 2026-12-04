-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.projModG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:47:10.4761+00:00
-- url     : https://prove2.me/submissions/8951d5d9-3708-460a-b509-2e2d7d5de007

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Theorems.hex_7f.hex_d6.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_piG_mL
import Theorems.hex_4f.hex_5f.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_projection_e0_mem_ideal
import Theorems.hex_b8.hex_bc.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_projection_f0_mem_ideal
import Theorems.hex_d2.hex_6f.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_projection_z0_mem_ideal
import Theorems.hex_8e.hex_60.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_piG_bw
import Theorems.hex_6e.hex_c6.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_piG_bwd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution {D : D7} (X : HidaSetting D) : ProjModG X := by
  intro v hv
  have h : v ∈ Submodule.span (IntAf X.B.I.F X.B.I.E)
      (Set.range X.e0 ∪ Set.range X.f0 ∪ {X.z0} ∪ Set.range X.bw ∪ Set.range X.bwd) ⊔ mL X.B.I X.B.g :=
    X.latticeSpan v hv
  have hle : Submodule.span (IntAf X.B.I.F X.B.I.E)
      (Set.range X.e0 ∪ Set.range X.f0 ∪ {X.z0} ∪ Set.range X.bw ∪ Set.range X.bwd) ⊔ mL X.B.I X.B.g
        ≤ PS X := by
    refine sup_le (Submodule.span_le.2 ?_) (fun m hm => piG_mL X hm)
    rintro _ ((((⟨a, rfl⟩ | ⟨a, rfl⟩) | h0) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact projection_e0_mem_ideal X a
    · exact projection_f0_mem_ideal X a
    · rw [Set.mem_singleton_iff] at h0; subst h0; exact projection_z0_mem_ideal X
    · exact piG_bw X i
    · exact piG_bwd X i
  exact hle h
end Formalism.L2.SG.PoincareInHH.Cut.GU
