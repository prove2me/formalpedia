-- Prove2me | solution 1 for UpperTheory.V.Pa.B2.scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:39:13.490391+00:00
-- url     : https://prove2.me/submissions/16dafcbd-e96b-4be5-bc7a-33136b82be95

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_f5.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ScalQuot
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
private theorem UpperTheory.V.Pa.B2.scal_quot {R R' V : Type} [CommRing R] [CommRing R'] [AddCommGroup V]
    [Module R V] [Module R' V] (Z B : Submodule R V) (Z' B' : Submodule R' V)
    (hZ : ∀ v, v ∈ Z ↔ v ∈ Z') (hB : ∀ v, v ∈ B ↔ v ∈ B') :
    ∃ e : (Z ⧸ B.comap Z.subtype) ≃+ (Z' ⧸ B'.comap Z'.subtype),
      ∀ (z : Z) (z' : Z'), z.1 = z'.1 → e (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  let f : Z ≃+ Z' :=
    { toFun := fun z => ⟨z.1, (hZ _).1 z.2⟩
      invFun := fun z => ⟨z.1, (hZ _).2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hf : (B.comap Z.subtype).toAddSubgroup.map (f : Z →+ Z') = (B'.comap Z'.subtype).toAddSubgroup := by
    ext z'
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hB _).1 hz
    · intro hz
      exact ⟨f.symm z', (hB _).2 hz, rfl⟩
  refine ⟨QuotientAddGroup.congr _ _ f hf, fun z z' h => ?_⟩
  have : z' = f z := Subtype.ext h.symm
  subst this
  rfl
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
namespace UpperTheory.V.Pa.B2
theorem _root_.solution :
    ∀ (A G : Type) [CommRing A] [Group G] [TopologicalSpace G] (M : FRep A G) (N : ℕ) [Module (ZMod N) M.X], ContAction (GlobalTheory.Published.zmodRep N M.ρ) ∧ Nonempty (H0 M.ρ ≃+ H0 (GlobalTheory.Published.zmodRep N M.ρ)) ∧ (∃ e : H1 M.ρ ≃+ H1 (GlobalTheory.Published.zmodRep N M.ρ), ∀ (z : Z1 M.ρ) (z' : Z1 (GlobalTheory.Published.zmodRep N M.ρ)), z.1 = z'.1 → e (Submodule.Quotient.mk z) = Submodule.Quotient.mk z') ∧ ∃ e : H2 M.ρ ≃+ H2 (GlobalTheory.Published.zmodRep N M.ρ), ∀ (z : Z2 M.ρ) (z' : Z2 (GlobalTheory.Published.zmodRep N M.ρ)), z.1 = z'.1 → e (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' := by
  intro A G _ _ _ M N _
  refine ⟨M.cont, ⟨?_⟩, ?_, ?_⟩
  · exact
      { toFun := fun z => ⟨z.1, z.2⟩
        invFun := fun z => ⟨z.1, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  · exact UpperTheory.V.Pa.B2.scal_quot _ _ _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · exact UpperTheory.V.Pa.B2.scal_quot _ _ _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
end UpperTheory.V.Pa.B2
