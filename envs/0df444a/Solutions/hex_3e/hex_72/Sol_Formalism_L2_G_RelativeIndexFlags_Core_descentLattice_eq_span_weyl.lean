-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.descentLattice_eq_span_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:43:31.698781+00:00
-- url     : https://prove2.me/submissions/ed564d20-b4bc-4f5f-91b7-eb33918769e9

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Theorems.hex_b5.hex_6d.Thm_Formalism_L2_G_RelativeIndexFlags_Core_int_comp
import Theorems.hex_2b.hex_27.Thm_Formalism_L2_G_RelativeIndexFlags_Core_rowAct_weyl_mem_span_integral
import Theorems.hex_a1.hex_95.Thm_Formalism_L2_G_RelativeIndexFlags_Core_rowAct_weyl_mem_descentLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_5c.Thm_Formalism_L2_G_Cmp_dw_eq
import Theorems.hex_85.hex_29.Thm_Formalism_L2_G_RelativeIndexFlags_Core_map_mem_weyl
import Theorems.hex_e3.hex_43.Thm_Formalism_L2_G_RelativeIndexFlags_Core_rowAct_cancel
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf]
    (hinj : Function.Injective (algebraMap O Kf)) (m : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : IsUnit g.det) :
    Dl0 O m lam (colSpan O g) = Submodule.span O
      ((fun f0 : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ =>
          (g.det ^ (-(lam (Fin.last m)))) • rowAct Kf g⁻¹ (map (Int.castRingHom Kf) f0)) ''
        (weyl ℤ (m + 1) (m + 1) le_rfl (nuOf lam) : Set (MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ))) := by
  apply le_antisymm
  · rw [dw_eq hinj m lam hlam g hg]
    rintro _ ⟨F0, ⟨f, hf, hfe⟩, rfl⟩
    have hfe' : map (algebraMap O Kf) f = rowAct Kf g F0 := hfe
    have hF0 : F0 = rowAct Kf g⁻¹ (map (algebraMap O Kf) f) := by
      rw [hfe', rowAct_cancel g⁻¹ g (Matrix.mul_nonsing_inv g hg)]
    show g.det ^ (-(lam (Fin.last m))) • F0 ∈ _
    rw [hF0]
    exact rowAct_weyl_mem_span_integral m _ g⁻¹ _ f hf
  · rw [Submodule.span_le]
    rintro _ ⟨f0, hf0, rfl⟩
    have h1 := rowAct_weyl_mem_descentLattice hinj m lam hlam g hg (map (Int.castRingHom O) f0) (map_mem_weyl le_rfl _ f0 hf0)
    rw [MvPolynomial.map_map, int_comp] at h1
    exact h1
end Formalism.L2.G.RelativeIndexFlags.Core
