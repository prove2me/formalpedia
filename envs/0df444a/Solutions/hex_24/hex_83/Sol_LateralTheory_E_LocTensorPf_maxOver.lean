-- Prove2me | solution 1 for LateralTheory.E.LocTensorPf.maxOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:08.80731+00:00
-- url     : https://prove2.me/submissions/f5832c18-8cdd-4a85-9a42-4ea0fe95b814

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_ae.hex_f4.Thm_LateralTheory_E_SHTensorPf_intPush
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
open IsLocalRing
namespace LateralTheory.E.LocTensorPf
theorem _root_.solution {A X B Z : CommRingCat.{0}} (x : A ⟶ X) (b : A ⟶ B) (u : X ⟶ Z) (v : B ⟶ Z) (hp : IsPushout x b u v)
    [IsLocalRing A] [IsLocalRing X] [IsLocalRing B] (hx : IsLocalHom x.hom) (hb : b.hom.IsIntegral)
    (M : Ideal Z) (hM : M.IsMaximal) :
    maximalIdeal X ≤ M.comap u.hom ∧ maximalIdeal B ≤ M.comap v.hom := by
  have hu : u.hom.IsIntegral := LateralTheory.E.SHTensorPf.intPush hp hb
  have hX : (M.comap u.hom).IsMaximal := by
    let _ := u.hom.toAlgebra
    have : Algebra.IsIntegral X Z := ⟨hu⟩
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
  have hXe : M.comap u.hom = maximalIdeal X := IsLocalRing.eq_maximalIdeal hX
  have hw : u.hom.comp x.hom = v.hom.comp b.hom := by
    have := congrArg CommRingCat.Hom.hom hp.w; simpa using this
  have hA : ((M.comap v.hom).comap b.hom) = maximalIdeal A := by
    rw [Ideal.comap_comap, ← hw, ← Ideal.comap_comap, hXe]
    ext a
    simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff x.hom a)
  have hB : (M.comap v.hom).IsMaximal := by
    let _ := b.hom.toAlgebra
    have : Algebra.IsIntegral A B := ⟨hb⟩
    have : (M.comap v.hom).IsPrime := Ideal.comap_isPrime v.hom M
    have hA' : ((M.comap v.hom).comap (algebraMap A B)).IsMaximal := by
      change ((M.comap v.hom).comap b.hom).IsMaximal
      rw [hA]; exact IsLocalRing.maximalIdeal.isMaximal A
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hA'
  exact ⟨hXe.symm.le, (IsLocalRing.eq_maximalIdeal hB).symm.le⟩
end LateralTheory.E.LocTensorPf
