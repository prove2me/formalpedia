-- Prove2me | solution 1 for GlobalTheory.InducedPBW.Injective.exists_rep_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:09:57.924136+00:00
-- url     : https://prove2.me/submissions/92cde1e7-95eb-433b-8601-c9aeff9d893c

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_8f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeSingleAdd
import Definitions.hex_5d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdXEqMonomial
import Definitions.hex_a0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UgMemSpanListProd
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPLinIsHomogeneous
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
import Theorems.hex_d3.hex_46.Thm_GlobalTheory_InducedPBW_Injective_isKC_iff
import Theorems.hex_e6.hex_87.Thm_GlobalTheory_InducedPBW_Injective_isKC_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_b5.Thm_GlobalTheory_InducedPBW_exists_rep
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MvPolynomial TensorProduct
noncomputable section
namespace GlobalTheory.InducedPBW.Injective
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
private lemma coordP_Eab (i j : PIx p q) :
    coordP i (Eab j.1.1 j.1.2) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [coordP, Eab]
  · have hne : ¬ (j.1.1 = i.1.1 ∧ j.1.2 = i.1.2) := fun h' =>
      h (Subtype.ext (Prod.ext h'.1.symm h'.2.symm))
    simp [coordP, Eab, h, Matrix.single_apply_of_ne (h := hne)]
private lemma isKC_sub' {x y : Mat p q} (hx : IsKC x) (hy : IsKC y) : IsKC (x - y) := by
  intro a b hab
  rw [Matrix.sub_apply, hx a b hab, hy a b hab, sub_zero]
end GlobalTheory.InducedPBW.Injective
namespace GlobalTheory.InducedPBW
end GlobalTheory.InducedPBW
end
end

set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Injective
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.InducedPBW.Injective
theorem _root_.solution (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (h : IsKLieAct act) :
    ∃ ρ : Ug p q →ₐ[ℂ] Module.End ℂ (MvPolynomial (PIx p q) ℂ ⊗[ℂ] V),
      (∀ x, IsKC x → ∀ v, ρ (ugι p q x) (zv 0 v) = zv 0 (act x v)) ∧
      ∀ n x, ∀ m ∈ degLt ℂ (PIx p q) V n,
        ρ (ugι p q x) m - mulLin coordP x m ∈ degLt ℂ (PIx p q) V n := by
  let _ : LinearOrder (PIx p q) :=
    LinearOrder.lift' (Fintype.equivFin (PIx p q)) (Fintype.equivFin (PIx p q)).injective
  have hK : ∀ x y : Mat p q, (∀ j, coordP j x = 0) → (∀ j, coordP j y = 0) →
      ∀ j, coordP j ⁅x, y⁆ = 0 := by
    intro x y hx hy
    rw [Ring.lie_def]
    exact (isKC_iff _).mpr (isKC_sub' (isKC_mul ((isKC_iff x).mp hx) ((isKC_iff y).mp hy))
      (isKC_mul ((isKC_iff y).mp hy) ((isKC_iff x).mp hx)))
  have hact : ∀ x y : Mat p q, (∀ j, coordP j x = 0) → (∀ j, coordP j y = 0) →
      act ⁅x, y⁆ = act x * act y - act y * act x := by
    intro x y hx hy
    rw [Ring.lie_def]
    exact h x y ((isKC_iff x).mp hx) ((isKC_iff y).mp hy)
  obtain ⟨ρ, hbr, hk, hdeg⟩ := exists_rep (R := ℂ) (ι := PIx p q) (g := Mat p q) (V := V)
    (fun ab => Eab ab.1.1 ab.1.2) coordP act
    (fun i j => by rw [coordP_Eab]; split_ifs <;> rfl) hK hact
  let f : Mat p q →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial (PIx p q) ℂ ⊗[ℂ] V) :=
    { ρ with
      map_lie' := fun {x y} => by
        show ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆
        rw [hbr, Ring.lie_def] }
  refine ⟨UniversalEnvelopingAlgebra.lift ℂ f, fun x hx v => ?_, fun n x m hm => ?_⟩
  · rw [show ugι p q x = UniversalEnvelopingAlgebra.ι ℂ x from rfl,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hk x ((isKC_iff x).mpr hx) v
  · rw [show ugι p q x = UniversalEnvelopingAlgebra.ι ℂ x from rfl,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hdeg n x m hm
end GlobalTheory.InducedPBW.Injective
