-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LoopBGenIdx.spanE_psL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:26:20.570263+00:00
-- url     : https://prove2.me/submissions/8a5c3a69-82f2-4b29-8e42-fcbbed641f08

import Mathlib
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_c4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvertibleIdealIndex_SubmodulePiToAddSubgroup
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Definitions.hex_b8.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBGenIdx
import Theorems.hex_3d.hex_25.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_exists_ne_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical nonZeroDivisors Pointwise
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBGenIdx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.L2.SG.Pf.LoopBGenIdx
theorem _root_.solution (u : Fin e → S.V) {I : Fin e → FractionalIdeal (𝓞 E)⁰ E} (hI : ∀ j, I j ≠ 0) :
    spanE S (psL u I) = Submodule.span E (Set.range u) := by
  apply le_antisymm
  · have : psL u I ≤ (Submodule.span E (Set.range u)).restrictScalars (𝓞 E) := by
      rw [psL, Submodule.span_le]
      rintro _ ⟨j, x, -, rfl⟩
      exact Submodule.smul_mem _ x (Submodule.subset_span ⟨j, rfl⟩)
    rw [spanE, Submodule.span_le]
    exact fun y hy => this hy
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨x, hx, hx0⟩ := exists_ne_mem (hI j)
    have h1 : x • u j ∈ spanE S (psL u I) := Submodule.subset_span (Submodule.subset_span ⟨j, x, hx, rfl⟩)
    have h2 := Submodule.smul_mem _ x⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hx0, one_smul] at h2
end Formalism.L2.SG.Pf.LoopBGenIdx
