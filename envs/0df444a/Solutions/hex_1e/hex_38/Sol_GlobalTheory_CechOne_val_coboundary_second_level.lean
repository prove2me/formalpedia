-- Prove2me | solution 1 for GlobalTheory.CechOne.val_coboundary_second_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:01:43.518373+00:00
-- url     : https://prove2.me/submissions/7d44d09f-3bcf-4652-b2e1-e28c2f213a41

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_CechOne_val_map
import Theorems.hex_42.hex_43.Thm_GlobalTheory_CechOne_val_nat
import Theorems.hex_bf.hex_d0.Thm_GlobalTheory_CechOne_cechPt_nat
import Theorems.hex_f5.hex_28.Thm_GlobalTheory_CechOne_cechPt_face
import Theorems.hex_c2.hex_d1.Thm_GlobalTheory_CechOne_cechPt_congr
import Theorems.hex_c2.hex_73.Thm_GlobalTheory_CechOne_alternating_sum_three_terms
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CechOne
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.CechOne
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (s : (free R).obj ((cech (fB A B)).obj (op ⦋1⦌)) ⟶ F) :
    val (cobd s) (Spec (CommRingCat.of (B ⊗[A] (B ⊗[A] B)))) (P2 A B) =
      ((onRings F).map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B)).toRingHom)).hom (val s (Spec (CommRingCat.of (B ⊗[A] B))) (P1 A B)) -
      ((onRings F).map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A B)
        (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)).toRingHom)).hom (val s (Spec (CommRingCat.of (B ⊗[A] B))) (P1 A B)) +
      ((onRings F).map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A B)
        (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B)).toRingHom)).hom (val s (Spec (CommRingCat.of (B ⊗[A] B))) (P1 A B)) := by
  have e : ∀ i : Fin 3, ((cech (fB A B)).δ i).app (op (Spec (CommRingCat.of (B ⊗[A] (B ⊗[A] B))))) (P2 A B) =
      ((cech (fB A B)).obj (op ⦋1⦌)).map (g2 A B i).op (P1 A B) := by
    intro i
    unfold P2 P1
    refine (cechPt_face (fB A B) 1 _ (y2 A B) (hy2 A B) i).trans ?_
    refine Eq.trans ?_ (cechPt_nat (fB A B) 1 (g2 A B i) _ (y1 A B) (hy1 A B)).symm
    apply cechPt_congr
    · fin_cases i <;>
      · simp only [g2]
        exact (spec_comp _ _ _ (by rw [AlgHom.toRingHom_eq_coe]; exact AlgHom.comp_algebraMap _)).symm
    · funext j
      fin_cases i <;> fin_cases j <;>
      · simp only [y1, y2, g2]
        refine (spec_comp _ _ _ ?_).symm
        ext b
        simp [Algebra.TensorProduct.one_def]
  change valHom R F _ (P2 A B) (cobd s) = _
  unfold cobd
  rw [map_sum, Fin.sum_univ_three]
  simp only [map_zsmul]
  simp only [valHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [val_map, val_map, val_map, e, e, e, val_nat, val_nat, val_nat]
  exact (alternating_sum_three_terms _ _ _).trans rfl
end GlobalTheory.CechOne
