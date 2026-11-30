-- Prove2me | Definitions.hex_b6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerTheoremOfLocalComponents
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerTheoremOfLocalComponents
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:29:57.202566+00:00
-- url     : https://prove2.me/theorems/b6ac47a8-3ac4-4b3e-a485-5b6f0fcbe750
-- title:
--   Selmer Theorem Of Local Components
-- statement:
--   Definitions and structural lemmas for Selmer Theorem Of Local Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerTheoremOfLocalComponents.lean

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_33.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfFinite
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
namespace GlobalTheory.SelAssemble
section Local
open IsLocalRing
end Local
section Maps
variable {Γ O Λ : Type} [Group Γ] [CommRing O] [CommRing Λ] [Algebra O Λ] {r : ℕ} (ρ : Γ →* GL (Fin r) O) (κ : Γ →* Λˣ)
  [TopologicalSpace Γ]
  {B B' B'' : Type} [AddCommGroup B] [Module Λ B] [AddCommGroup B'] [Module Λ B'] [AddCommGroup B''] [Module Λ B'']
  [TopologicalSpace B] [DiscreteTopology B] [TopologicalSpace B'] [DiscreteTopology B']
  [TopologicalSpace B''] [DiscreteTopology B'']
theorem h1Map_mk (f : B →ₗ[Λ] B') (z : Z1 (repOn ρ κ B)) (z' : Z1 (repOn ρ κ B'))
    (h : ∀ g c, z'.1 g c = f (z.1 g c)) :
    h1Map ρ κ f (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  change Submodule.Quotient.mk _ = _
  congr 1
  exact Subtype.ext (funext fun g => funext fun c => (h g c).symm)
theorem h1Map_comp (f : B →ₗ[Λ] B') (g : B' →ₗ[Λ] B'') (h : B →ₗ[Λ] B'') (e : ∀ b, h b = g (f b))
    (x : H1 (repOn ρ κ B)) : h1Map ρ κ g (h1Map ρ κ f x) = h1Map ρ κ h x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  exact Subtype.ext (funext fun g => funext fun c => (e _).symm)
theorem h1Map_id (f : B →ₗ[Λ] B) (e : ∀ b, f b = b) (x : H1 (repOn ρ κ B)) : h1Map ρ κ f x = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact h1Map_mk ρ κ f z z fun g c => (e _).symm
theorem h1Map_add (f g h : B →ₗ[Λ] B') (e : ∀ b, h b = f b + g b) (x : H1 (repOn ρ κ B)) :
    h1Map ρ κ h x = h1Map ρ κ f x + h1Map ρ κ g x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_add]
  congr 1
  exact Subtype.ext (funext fun g => funext fun c => e _)
theorem h1Map_smul (a : Λ) (f h : B →ₗ[Λ] B') (e : ∀ b, h b = a • f b) (x : H1 (repOn ρ κ B)) :
    h1Map ρ κ h x = a • h1Map ρ κ f x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = a • Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (funext fun g => funext fun c => e _)
end Maps
def Dsc (B : Type) : Type := B
instance (B : Type) [AddCommGroup B] : AddCommGroup (Dsc B) := inferInstanceAs (AddCommGroup B)
instance (Λ B : Type) [CommRing Λ] [AddCommGroup B] [Module Λ B] : Module Λ (Dsc B) := inferInstanceAs (Module Λ B)
instance (B : Type) : TopologicalSpace (Dsc B) := ⊥
instance (B : Type) : DiscreteTopology (Dsc B) := ⟨rfl⟩
def toDsc (Λ B : Type) [CommRing Λ] [AddCommGroup B] [Module Λ B] : B ≃ₗ[Λ] Dsc B := LinearEquiv.refl Λ B
def dscMap {Λ B B' : Type} [CommRing Λ] [AddCommGroup B] [Module Λ B] [AddCommGroup B'] [Module Λ B']
    (f : B →ₗ[Λ] B') : Dsc B →ₗ[Λ] Dsc B' := f
section Functor
open CategoryTheory
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw} {s : X.Sig i} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ] {κ : GE N →* Λˣ}
  {Q : Finset (PlE D.host)} (hM : SelMaps bkP i s κ Q)
def selMap {B B' : Type} [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B]
    [AddCommGroup B'] [Module Λ B'] [TopologicalSpace B'] [DiscreteTopology B'] (f : B →ₗ[Λ] B') :
    ↥(selOn bkP i (Tgl i s) κ B Q) →ₗ[Λ] ↥(selOn bkP i (Tgl i s) κ B' Q) :=
  (h1Map (Tgl i s) κ f).restrict fun x hx => hM B B' f ⟨x, hx, rfl⟩
def selF : ModuleCat.{0} Λ ⥤ ModuleCat.{0} Λ where
  obj B := ModuleCat.of Λ ↥(selOn bkP i (Tgl i s) κ (Dsc B) Q)
  map f := ModuleCat.ofHom (selMap hM (dscMap f.hom))
  map_id B := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact h1Map_id _ _ _ (fun _ => rfl) _
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact (h1Map_comp (Tgl i s) κ (dscMap f.hom) (dscMap g.hom) (dscMap (f ≫ g).hom) (fun _ => rfl) x.1).symm
instance : (selF hM).Additive where
  map_add {_ _ f g} := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact h1Map_add (Tgl i s) κ (dscMap f.hom) (dscMap g.hom) (dscMap (f + g).hom) (fun _ => rfl) x.1
instance : (selF hM).Linear Λ where
  map_smul f a := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact h1Map_smul (Tgl i s) κ a (dscMap f.hom) (dscMap (a • f).hom) (fun _ => rfl) x.1
def selDsc (B : Type) [AddCommGroup B] [Module Λ B] [TopologicalSpace B] [DiscreteTopology B] :
    ↥(selOn bkP i (Tgl i s) κ (Dsc B) Q) ≃ₗ[Λ] ↥(selOn bkP i (Tgl i s) κ B Q) :=
  LinearEquiv.ofLinear (selMap hM (toDsc Λ B).symm.toLinearMap) (selMap hM (toDsc Λ B).toLinearMap)
    (LinearMap.ext fun x => Subtype.ext ((h1Map_comp (Tgl i s) κ (toDsc Λ B).toLinearMap (toDsc Λ B).symm.toLinearMap
      LinearMap.id (fun _ => rfl) x.1).trans (h1Map_id _ _ _ (fun _ => rfl) _)))
    (LinearMap.ext fun x => Subtype.ext ((h1Map_comp (Tgl i s) κ (toDsc Λ B).symm.toLinearMap (toDsc Λ B).toLinearMap
      LinearMap.id (fun _ => rfl) x.1).trans (h1Map_id _ _ _ (fun _ => rfl) _)))
end Functor
section GroupRing
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
  (i : X.Tw) (M : ℕ) (ι : Type) [Fintype ι]
variable {X M ι} (bkP : BKPh X)
end GroupRing
end GlobalTheory.SelAssemble
end


