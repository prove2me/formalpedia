-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_B_equiv_ea4f0035aa44
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:52.544779+00:00
-- url     : https://prove2.me/submissions/a0ad589a-5d19-469a-a1a0-2f22f0969a98

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
import Theorems.hex_d8.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFDegree_equiv_3b6592683a09
import Theorems.hex_d7.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_Generated_equiv_67711faab90f
import Theorems.hex_6e.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_GradedMod_equiv_bab59235570c
import Theorems.hex_e4.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_IsGradedHom_equiv_a15063e9bd3b
import Theorems.hex_f3.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_PrimeFiltration_equiv_055a468f012b
import Theorems.hex_13.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_bundleA_equiv_9a6f65d8882f
import Theorems.hex_41.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_chartRingI_equiv_6c221ab935ac
import Theorems.hex_91.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_chartRing_equiv_3295007ad279
import Theorems.hex_16.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_dimCl_equiv_c39cbd206b03
import Theorems.hex_07.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lineX_equiv_6acfbe997019
import Theorems.hex_c3.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lmul_equiv_a9ac80d74948
import Theorems.hex_aa.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lpow_equiv_da141a3f94b8
import Theorems.hex_70.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_polyGraded_equiv_07714b7c3c16
import Theorems.hex_a7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_secs_equiv_51d02eb19002
import Theorems.hex_6f.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_twist_equiv_61178bbb85a9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω} {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace DoubleCech
theorem _root_.solution {B : (∀ k, Finset (ι k)) → Submodule F Ω}
    (hBm : ∀ I I' : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → (∀ k, (I' k).Nonempty) → (∀ k, I k ⊆ I' k) →
      CellMeets y I' → B I ≤ B I') (n : ℕ) :
    Nonempty (Staircase.H (fun q => DoubleCech.dC y B hBm q) n ≃ₗ[F] cellHOf F y B n) := by
  let e0 : ↥(LinearMap.ker (DoubleCech.dC y B hBm n)) ≃ₗ[F] ↥(cellZOf F y B n) :=
    { toFun := fun z => ⟨z.1.1, z.1.2, congrArg Subtype.val (LinearMap.mem_ker.1 z.2)⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, LinearMap.mem_ker.2 (Subtype.ext z.2.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨Submodule.Quotient.equiv _ _ e0 ?_⟩
  cases n with
  | zero =>
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw0 : (w : ↥(cellCOf F B 0)) = 0 := (Submodule.mem_bot F).1 hw
      show ((e0 w : ↥(cellZOf F y B 0)) : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι 0 → Ω) ∈ (⊥ : Submodule F _)
      rw [Submodule.mem_bot]
      exact congrArg Subtype.val hw0
    · intro hz
      refine ⟨e0.symm z, ?_, e0.apply_symm_apply z⟩
      show ((e0.symm z : ↥(LinearMap.ker (DoubleCech.dC y B hBm 0))) : ↥(cellCOf F B 0)) ∈ (⊥ : Submodule F _)
      rw [Submodule.mem_bot]
      exact Subtype.ext ((Submodule.mem_bot F).1 hz)
  | succ n =>
    ext z
    constructor
    · rintro ⟨w, ⟨t, ht⟩, rfl⟩
      exact ⟨t.1, t.2, congrArg Subtype.val ht⟩
    · rintro ⟨t, htm, htz⟩
      refine ⟨e0.symm z, ⟨⟨t, htm⟩, Subtype.ext htz⟩, e0.apply_symm_apply z⟩
end DoubleCech
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
