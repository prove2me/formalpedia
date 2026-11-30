-- Prove2me | solution 1 for LateralTheory.E.ColimHensPf.ColimHens_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:14:51.081745+00:00
-- url     : https://prove2.me/submissions/f3e98e25-35f5-4e50-9752-27ecfa7c4138

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
import Theorems.hex_40.hex_c2.Thm_LateralTheory_E_ColimHensPf_beta_nat
import Theorems.hex_12.hex_70.Thm_LateralTheory_E_ColimHensPf_iota_nat
import Theorems.hex_c9.hex_9a.Thm_LateralTheory_E_ColimHensPf_mapI
import Theorems.hex_d8.hex_63.Thm_LateralTheory_E_ColimHensPf_phi_eq
import Theorems.hex_3d.hex_b8.Thm_LateralTheory_E_ColimHensPf_KofI
import Theorems.hex_1f.hex_1c.Thm_LateralTheory_E_ColimHensPf_rep
import Theorems.hex_67.hex_6a.Thm_LateralTheory_E_ColimHensPf_rep_above
import Theorems.hex_fd.hex_5f.Thm_LateralTheory_E_ColimHensPf_zero_later
import Theorems.hex_be.hex_3f.Thm_LateralTheory_E_ColimHensPf_Krep
import Theorems.hex_7b.hex_54.Thm_LateralTheory_E_ColimHensPf_memK_descend
import Theorems.hex_86.hex_91.Thm_LateralTheory_E_ColimHensPf_poly_lift
import Theorems.hex_c6.hex_6e.Thm_LateralTheory_E_ColimHensPf_ev_map
import Theorems.hex_7a.hex_b3.Thm_LateralTheory_E_ColimHensPf_pmap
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
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.ColimHensPf
open LateralTheory.E.ColimHensPf
namespace LateralTheory.E.ColimHensPf
theorem _root_.solution : LateralTheory.E.HensCut.ColimHens := by
  intro B _ I J _ _ D β c hc ha hb hcc
  refine ⟨I.map (phi β c), ⟨?_, ?_⟩, ⟨RingEquiv.ofBijective
    (Ideal.quotientMap (I.map (phi β c)) (phi β c) Ideal.le_comap_map) ⟨?_, ?_⟩⟩⟩
  ·
    intro k hk
    rw [Ideal.mem_jacobson_bot]
    intro y
    obtain ⟨j, x, hx, hxe⟩ := Krep β hc I (Ideal.mul_mem_right y _ hk)
    obtain ⟨j', f, hu⟩ := hb j x hx
    have := hu.map (c.ι.app j').hom
    rw [iota_nat, map_add, map_one, hxe, add_comm] at this
    exact this
  ·
    intro g hg a₀ hev hder
    by_cases hnt : Nontrivial c.pt
    swap
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨a₀, Subsingleton.elim _ _, by rw [sub_self]; exact zero_mem _⟩
    obtain ⟨j1, hj1⟩ := poly_lift hc g
    haveI : Nontrivial (((Functor.const J).obj c.pt).obj j1) := hnt
    obtain ⟨p, hp, -, hpm⟩ := Polynomial.lifts_and_degree_eq_and_monic hj1 hg
    obtain ⟨w, hw⟩ := hder.exists_right_inv
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (I.map (phi β c))), Ideal.Quotient.eq] at hw
    obtain ⟨j2, f12, b0, hb0⟩ := rep_above hc j1 a₀
    obtain ⟨j3, f23, v, hv⟩ := rep_above hc j2 u
    set p3 := p.map (D.map (f12 ≫ f23)).hom with hp3
    set b3 := (D.map f23).hom b0 with hb3
    have hp3g : p3.map (c.ι.app j3).hom = g := by rw [hp3, pmap, hp]
    have hb3a : (c.ι.app j3).hom b3 = a₀ := by rw [hb3, iota_nat, hb0]
    have hy1 : (c.ι.app j3).hom (p3.eval b3) ∈ I.map (phi β c) := by
      rw [ev_map, hp3g, hb3a]; exact hev
    have hy2 : (c.ι.app j3).hom (p3.derivative.eval b3 * v - 1) ∈ I.map (phi β c) := by
      rw [map_sub, map_mul, map_one, ev_map, ← Polynomial.derivative_map, hp3g, hb3a, hv]; exact hw
    obtain ⟨j4, f34, h4⟩ := memK_descend β hc I _ hy1
    obtain ⟨j5, f45, h5⟩ := memK_descend β hc I ((D.map f34).hom (p3.derivative.eval b3 * v - 1))
      (by rw [iota_nat]; exact hy2)
    let h := f34 ≫ f45
    set P := p3.map (D.map h).hom with hP
    set b := (D.map h).hom b3 with hb
    have hPm : P.Monic := (hpm.map _).map _
    have hPe : P.eval b ∈ I.map (β.app j5).hom := by
      rw [hP, hb, ← ev_map]
      have := mapI β I f45 h4
      simpa [h] using this
    have hPd : IsUnit (Ideal.Quotient.mk (I.map (β.app j5).hom) (P.derivative.eval b)) := by
      have e : (D.map h).hom (p3.derivative.eval b3 * v - 1) = P.derivative.eval b * (D.map h).hom v - 1 := by
        rw [map_sub, map_mul, map_one, ev_map, ← Polynomial.derivative_map]
      have h5' : P.derivative.eval b * (D.map h).hom v - 1 ∈ I.map (β.app j5).hom := by
        rw [← e]; simpa [h] using h5
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ ((D.map h).hom v)) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      exact h5'
    obtain ⟨j6, f56, a, ha1, ha2⟩ := hcc j5 P b hPm hPe hPd
    refine ⟨(c.ι.app j6).hom a, ?_, ?_⟩
    · have hr := ha1.map (f := (c.ι.app j6).hom)
      rwa [pmap, hP, pmap, hp3g] at hr
    · have := KofI β c I ha2
      rwa [map_sub, iota_nat, hb, iota_nat, hb3a] at this
  ·
    rw [injective_iff_map_eq_zero]
    intro a ha0
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at ha0
    obtain ⟨j, x, hx, hxe⟩ := Krep β hc I ha0
    obtain ⟨j', f, hf⟩ := zero_later hc ((β.app j).hom b - x)
      (by rw [map_sub, hxe, phi_eq, sub_self])
    rw [map_sub, sub_eq_zero, beta_nat] at hf
    have hm : (β.app j').hom b ∈ I.map (β.app j').hom := by rw [hf]; exact mapI β I f hx
    apply (ha j').1
    rw [map_zero, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hm
  ·
    intro z
    obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨j, y, rfl⟩ := rep hc z'
    obtain ⟨w, hw⟩ := (ha j).2 (Ideal.Quotient.mk _ y)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨Ideal.Quotient.mk I b, ?_⟩
    rw [Ideal.quotientMap_mk] at hw ⊢
    rw [Ideal.Quotient.eq] at hw ⊢
    have := KofI β c I hw
    rwa [map_sub, phi_eq] at this
end LateralTheory.E.ColimHensPf
