-- Prove2me | solution 1 for GroundTheory.Automorphic.IsSubquotient.exists_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:57.955861+00:00
-- url     : https://prove2.me/submissions/14d99d92-11a0-48c1-bd75-0f4f60dcaf53

import Mathlib
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function
variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W] {ρ : Representation ℂ G V} {π : Representation ℂ G W}
namespace GroundTheory.Automorphic
namespace IsSubquotient
theorem _root_.solution [π.IsIrreducible] [ρ.IsIrreducible]
    (h : IsSubquotient π ρ) : ∃ e : Representation.IntertwiningMap π ρ, Bijective e := by
  obtain ⟨C, p, hp⟩ := h
  obtain ⟨x, hx⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have hC : C = ⊤ := (eq_bot_or_eq_top C).resolve_left fun hC => hx (by
    obtain ⟨c, rfl⟩ := hp x
    have hc : (c : V) ∈ (⊥ : Subrepresentation ρ).toSubmodule := by rw [← hC]; exact c.2
    rw [show c = 0 from Subtype.ext ((Submodule.mem_bot ℂ).1 hc), map_zero])
  have hCtop : ∀ v : V, v ∈ C.toSubmodule := fun v => by rw [hC]; trivial

  let K : Subrepresentation ρ := ⟨(LinearMap.ker p.toLinearMap).map C.toSubmodule.subtype, by
    rintro g _ ⟨c, hc, rfl⟩
    refine ⟨C.toRepresentation g c, ?_, rfl⟩
    have hc' : p c = 0 := hc
    show p (C.toRepresentation g c) = 0
    rw [Representation.IntertwiningMap.isIntertwining, hc', map_zero]⟩
  have hK : K = ⊥ := (eq_bot_or_eq_top K).resolve_right fun hK => hx (by
    obtain ⟨c, rfl⟩ := hp x
    have hc : (c : V) ∈ K.toSubmodule := by rw [hK]; trivial
    obtain ⟨c', hc', hcc'⟩ := hc
    rw [show c = c' from Subtype.ext hcc'.symm]
    exact hc')
  have hpinj : Injective p := (injective_iff_map_eq_zero _).2 fun c hc => Subtype.ext (by
    have hmem : (c : V) ∈ K.toSubmodule := ⟨c, hc, rfl⟩
    rw [hK] at hmem
    exact (Submodule.mem_bot ℂ).1 hmem)
  let e₀ : C.toSubmodule ≃ₗ[ℂ] W := LinearEquiv.ofBijective p.toLinearMap ⟨hpinj, hp⟩
  have he₀ : ∀ c, e₀ c = p c := fun c => rfl
  refine ⟨⟨C.toSubmodule.subtype ∘ₗ e₀.symm.toLinearMap, fun g => LinearMap.ext fun y => ?_⟩,
    ⟨?_, fun v => ⟨e₀ ⟨v, hCtop v⟩, by simp⟩⟩⟩
  · obtain ⟨c, rfl⟩ := e₀.surjective y
    have h1 : π g (e₀ c) = e₀ (C.toRepresentation g c) := by
      rw [he₀, he₀, Representation.IntertwiningMap.isIntertwining]
    simp only [LinearMap.coe_comp, comp_apply, LinearEquiv.coe_coe, h1,
      LinearEquiv.symm_apply_apply, Submodule.coe_subtype]
    rfl
  · intro a b hab
    exact e₀.symm.injective (Subtype.ext hab)
end IsSubquotient
end GroundTheory.Automorphic
