-- Prove2me | solution 1 for LateralTheory.E.ColimPf.RigidPf.etale_lift_to_strict_local_ring_unique_on_residue_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:02:37.60176+00:00
-- url     : https://prove2.me/submissions/87e31d8a-95fe-47f7-956c-0988312d384b

import Definitions.hex_7d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits
import Definitions.hex_6b.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_EtaleLiftToStrictLocalRingUniqueOnResidueField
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.ColimPf LateralTheory.E.ColimPf.RigidPf
namespace LateralTheory.E.ColimPf.RigidPf
theorem _root_.solution : LateralTheory.E.ColimPf.Rigid := by
  intro A B O Ω _ ψ g hg hloc u v huv hψ
  let : Algebra A B := g.hom.toAlgebra
  let : Algebra A O := (g ≫ u).hom.toAlgebra
  have : Algebra.Etale A B := hg
  let u' : B →ₐ[A] O := { u.hom with commutes' := fun _ => rfl }
  have hv : ∀ a, v.hom (g.hom a) = (g ≫ u).hom a := fun a => by rw [huv]; rfl
  let v' : B →ₐ[A] O := { v.hom with commutes' := hv }
  obtain ⟨e, he, hsp⟩ : ∃ e, IsIdempotentElem e ∧ KaehlerDifferential.ideal A B = B ⊗[A] B ∙ e :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg A B)).mp <|
      (Ideal.cotangent_subsingleton_iff _).mp <| inferInstanceAs <| Subsingleton Ω[B⁄A]
  let w : B ⊗[A] B →ₐ[A] O := Algebra.TensorProduct.productMap u' v'
  have hψu : ∀ b, ψ (v.hom b) = ψ (u.hom b) := fun b => (DFunLike.congr_fun hψ b).symm
  have hpt : ∀ t : B ⊗[A] B, ψ (w t) = ψ (u.hom (Algebra.TensorProduct.lmul' A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [w, Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
      change ψ (u.hom x) * ψ (v.hom y) = ψ (u.hom x) * ψ (u.hom y)
      rw [hψu]
    | add x y hx hy => simp only [map_add, hx, hy]
  have he0 : e ∈ KaehlerDifferential.ideal A B := by rw [hsp]; exact Submodule.mem_span_singleton_self e
  have hwe : ψ (w e) = 0 := by
    rw [hpt]
    have : Algebra.TensorProduct.lmul' A e = 0 := he0
    rw [this, map_zero, map_zero]
  have hwe0 : w e = 0 := by
    have hu : IsUnit (1 - w e) := hloc _ (by rw [map_sub, map_one, hwe, sub_zero]; exact one_ne_zero)
    have hid : w e * (1 - w e) = 0 := by
      have := (he.map w).eq
      rw [mul_sub, mul_one, this, sub_self]
    simpa using (hu.mul_left_eq_zero).1 hid
  ext b
  have hb : b ⊗ₜ[A] (1 : B) - 1 ⊗ₜ b ∈ KaehlerDifferential.ideal A B := by
    rw [KaehlerDifferential.ideal, RingHom.mem_ker, map_sub]
    simp
  rw [hsp] at hb
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hb
  have := congrArg w hr
  rw [smul_eq_mul, map_mul, hwe0, mul_zero, map_sub] at this
  simp only [w, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul] at this
  exact sub_eq_zero.1 this.symm
end LateralTheory.E.ColimPf.RigidPf
