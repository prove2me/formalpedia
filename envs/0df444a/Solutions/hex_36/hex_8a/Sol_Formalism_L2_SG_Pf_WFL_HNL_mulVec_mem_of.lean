-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.HNL.mulVec_mem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:47:32.000584+00:00
-- url     : https://prove2.me/submissions/97543400-437c-4834-a018-fbad50dda752

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Theorems.hex_04.hex_0f.Thm_Formalism_L2_SG_Pf_WFL_HNL_spanLt_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}
namespace Formalism.L2.SG.Pf.WFL.HNL
theorem _root_.solution {g : Matrix (Fin n) (Fin n) ℂ} (hg : ∀ a : Fin r, (g - 1) *ᵥ e a ∈ spanLt e a.1)
    (a : ℕ) {x : Fin n → ℂ} (hx : x ∈ spanLt e a) : g *ᵥ x ∈ spanLt e a := by
  have key : spanLt e a ≤ (spanLt e a).comap (Matrix.mulVecLin g) := by
    show Submodule.span ℂ _ ≤ _
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    have hb' : b.1 < a := hb
    have hsplit : g *ᵥ e b = (g - 1) *ᵥ e b + e b := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    show Matrix.mulVecLin g (e b) ∈ spanLt e a
    rw [Matrix.mulVecLin_apply, hsplit]
    exact add_mem (spanLt_mono e hb'.le (hg b)) (Submodule.subset_span ⟨b, hb', rfl⟩)
  exact key hx
end Formalism.L2.SG.Pf.WFL.HNL
