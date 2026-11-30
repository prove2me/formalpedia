-- Prove2me | Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
-- name    : Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:44:25.813564+00:00
-- url     : https://prove2.me/theorems/35841c18-3d1c-56e2-9dad-93f88d71a87c
-- title:
--   SRel TPf
-- statement:
--   Definitions and structural lemmas for SRel TPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SRelTPf.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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


set_option autoImplicit false
noncomputable section
namespace LateralTheory.Q.SRelT
open UpperTheory.V.ZK
def Gen (M : Type) [AddCommGroup M] (r : ℕ) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F), Module.Free ℤ F ∧ Module.Finite ℤ F ∧ Module.finrank ℤ F ≤ r ∧
    ∃ f : F →+ M, Function.Surjective f
theorem Gen.ext {M1 M2 M3 : Type} [AddCommGroup M1] [AddCommGroup M2] [AddCommGroup M3] {a b : ℕ}
    (f : M1 →+ M2) (g : M2 →+ M3) (hfg : ∀ x, g x = 0 → ∃ y, f y = x) (h1 : Gen M1 a) (h3 : Gen M3 b) :
    Gen M2 (a + b) := by
  obtain ⟨F, _, a1, a2, a3, φ, hφ⟩ := h1
  obtain ⟨E, _, b1, b2, b3, ψ, hψ⟩ := h3
  let g' := g.toIntLinearMap
  let E' : Submodule ℤ E := (LinearMap.range g').comap ψ.toIntLinearMap
  let u : E' →ₗ[ℤ] LinearMap.range g' :=
    LinearMap.codRestrict _ (ψ.toIntLinearMap ∘ₗ E'.subtype) fun x => x.2
  obtain ⟨w, hw⟩ := Module.projective_lifting_property g'.rangeRestrict u g'.surjective_rangeRestrict
  refine ⟨F × E', inferInstance, inferInstance, inferInstance, ?_, (f.comp φ).coprod w.toAddMonoidHom, ?_⟩
  · rw [Module.finrank_prod]
    have := Submodule.finrank_le E'
    omega
  · intro m
    obtain ⟨x, hx⟩ := hψ (g m)
    have hx' : x ∈ E' := ⟨m, hx.symm⟩
    have e : g (w ⟨x, hx'⟩) = ψ x := congrArg Subtype.val (LinearMap.congr_fun hw ⟨x, hx'⟩)
    obtain ⟨y, hy⟩ := hfg (m - w ⟨x, hx'⟩) (by rw [map_sub, e, hx, sub_self])
    obtain ⟨z, rfl⟩ := hφ y
    exact ⟨(z, ⟨x, hx'⟩), by simp [hy]⟩
open CategoryTheory Limits groupHomology
section Cat
variable {k G : Type} [CommRing k] [Group G]
end Cat
section Perm
variable (k : Type) [CommRing k] {G : Type} [Group G] {q : ℕ} [NeZero q] (p : G →* Multiplicative (ZMod q))
def tr : Representation k G (ZMod q → k) where
  toFun g := LinearMap.funLeft k k fun j => j + Multiplicative.toAdd (p g)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [add_assoc]
def trIso (hp : Function.Surjective p) : Rep.of (tr k p) ≅ Rep.coind p.ker.subtype (Rep.trivial k p.ker k) :=
  Rep.mkIso <| .mk (LinearEquiv.ofBijective
    (LinearMap.codRestrict (Representation.coindV p.ker.subtype (Representation.trivial k p.ker k))
      (LinearMap.funLeft k k fun h : G => Multiplicative.toAdd (p h)) fun F => (Representation.mem_coindV _ _ _).2 fun g h => by
      have : p g = 1 := g.2
      simp [this]) <| by
      constructor
      · intro F F' h
        funext j
        obtain ⟨g, hg⟩ := hp (Multiplicative.ofAdd j)
        have : F (Multiplicative.toAdd (p g)) = F' (Multiplicative.toAdd (p g)) := congrFun (congrArg Subtype.val h) g
        simpa [hg] using this
      · intro f
        choose σ hσ using hp
        refine ⟨fun j => f.1 (σ (Multiplicative.ofAdd j)), Subtype.ext (funext fun h => ?_)⟩
        have := f.2 ⟨σ (p h) * h⁻¹, by simp [MonoidHom.mem_ker, hσ]⟩ h
        show f.1 (σ (p h)) = f.1 h
        simpa using this)
    fun g => by
      refine LinearMap.ext fun F => Subtype.ext (funext fun h => ?_)
      show F (Multiplicative.toAdd (p h) + Multiplicative.toAdd (p g)) = F (Multiplicative.toAdd (p (h * g)))
      simp
end Perm
end LateralTheory.Q.SRelT
end


