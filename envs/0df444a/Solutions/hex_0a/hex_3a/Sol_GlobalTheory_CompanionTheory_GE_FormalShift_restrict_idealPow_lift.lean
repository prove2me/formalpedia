-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.FormalShift.restrict_idealPow_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:37.855499+00:00
-- url     : https://prove2.me/submissions/1315a0b8-35de-48b2-a94a-24168446238e

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_e0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineRestrictionFunctionsNaturality
import Theorems.hex_67.hex_3b.Thm_GlobalTheory_CompanionTheory_GE_hom_eq_zero_of_affineOpens
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_19.hex_52.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_idealPow__app_7f80f50bdee3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct Opposite
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.FormalShift
attribute [local instance] algebraOfOver
namespace GlobalTheory.CompanionTheory.GE.FormalShift
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X Z : Scheme.{0}} [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] (φ : Z ⟶ X) (V : X.Opens) (hV : IsAffineOpen V) [IsNoetherianRing Γ(X, V)], letI : (φ ⁻¹ᵁ V).toScheme.Over (Spec (.of Γ(X, V))) := ⟨φ ∣_ V ≫ hV.isoSpec.hom⟩; (∀ (W : (φ ⁻¹ᵁ V).toScheme.Opens) (a : A), ((φ ⁻¹ᵁ V).ι.appIso W).hom (toFunctions (A := A) ((φ ⁻¹ᵁ V).ι ''ᵁ W) a) = toFunctions (A := Γ(X, V)) W (toFunctions (A := A) V a)) → ∀ (G : Z.Modules) [G.IsQuasicoherent] (m : ℕ), ∃ g : (idealPow I G m).restrict (φ ⁻¹ᵁ V).ι ⟶ idealPow (Ideal.map (toFunctions (A := A) V) I) (G.restrict (φ ⁻¹ᵁ V).ι) m, g ≫ idealPowι (Ideal.map (toFunctions (A := A) V) I) (G.restrict (φ ⁻¹ᵁ V).ι) m = (Scheme.Modules.restrictFunctor (φ ⁻¹ᵁ V).ι).map (idealPowι I G m) := by
  intro A _ _ I X Z _ _ φ V hV _
  letI : (φ ⁻¹ᵁ V).toScheme.Over (Spec (.of Γ(X, V))) := ⟨φ ∣_ V ≫ hV.isoSpec.hom⟩
  intro hcomp G _ m
  haveI : (G.restrict (φ ⁻¹ᵁ V).ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor _ _
  have hf : (Scheme.Modules.restrictFunctor (φ ⁻¹ᵁ V).ι).map (idealPowι I G m) ≫
      cokernel.π (idealSumMap (G.restrict (φ ⁻¹ᵁ V).ι)
        (Ideal.map (toFunctions (A := A) V) I ^ m)) = 0 := by
    refine hom_eq_zero_of_affineOpens _ fun U s ↦ ?_
    have hU : IsAffineOpen (U : (φ ⁻¹ᵁ V).toScheme.Opens) := U.2
    have hU' : IsAffineOpen ((φ ⁻¹ᵁ V).ι ''ᵁ (U : (φ ⁻¹ᵁ V).toScheme.Opens)) :=
      hU.image_of_isOpenImmersion _
    have h1 : (idealPowι I G m).app ((φ ⁻¹ᵁ V).ι ''ᵁ (U : (φ ⁻¹ᵁ V).toScheme.Opens)) s ∈
        (Ideal.map (toFunctions (A := A) ((φ ⁻¹ᵁ V).ι ''ᵁ (U : (φ ⁻¹ᵁ V).toScheme.Opens))) (I ^ m) • ⊤ :
          Submodule _ _) :=
      (Set.ext_iff.1 (range_idealPowι_app I G hU' m) _).1 ⟨s, rfl⟩
    have hJ : ∀ a ∈ Ideal.map
        (toFunctions (A := A) ((φ ⁻¹ᵁ V).ι ''ᵁ (U : (φ ⁻¹ᵁ V).toScheme.Opens))) (I ^ m),
        ((φ ⁻¹ᵁ V).ι.appIso (U : (φ ⁻¹ᵁ V).toScheme.Opens)).hom a ∈
          Ideal.map (toFunctions (A := Γ(X, V)) (U : (φ ⁻¹ᵁ V).toScheme.Opens))
            (Ideal.map (toFunctions (A := A) V) I ^ m) := by
      intro a ha
      have h := Ideal.mem_map_of_mem ((φ ⁻¹ᵁ V).ι.appIso (U : (φ ⁻¹ᵁ V).toScheme.Opens)).hom.hom ha
      rw [Ideal.map_map] at h
      rw [← Ideal.map_pow, Ideal.map_map]
      convert h using 2
      ext r
      exact (hcomp U r).symm
    have h2 : ∀ x ∈ (Ideal.map
        (toFunctions (A := A) ((φ ⁻¹ᵁ V).ι ''ᵁ (U : (φ ⁻¹ᵁ V).toScheme.Opens))) (I ^ m) • ⊤ :
          Submodule Γ(Z, (φ ⁻¹ᵁ V).ι ''ᵁ (U : (φ ⁻¹ᵁ V).toScheme.Opens))
            Γ(G, (φ ⁻¹ᵁ V).ι ''ᵁ (U : (φ ⁻¹ᵁ V).toScheme.Opens))),
        (G.restrictAppIso (φ ⁻¹ᵁ V).ι U).inv x ∈
          (Ideal.map (toFunctions (A := Γ(X, V)) (U : (φ ⁻¹ᵁ V).toScheme.Opens))
            (Ideal.map (toFunctions (A := A) V) I ^ m) • ⊤ :
              Submodule Γ((φ ⁻¹ᵁ V).toScheme, (U : (φ ⁻¹ᵁ V).toScheme.Opens))
                Γ(G.restrict (φ ⁻¹ᵁ V).ι, (U : (φ ⁻¹ᵁ V).toScheme.Opens))) := by
      intro x hx
      refine Submodule.smul_induction_on
        (p := fun x ↦ (G.restrictAppIso (φ ⁻¹ᵁ V).ι U).inv x ∈
          (Ideal.map (toFunctions (A := Γ(X, V)) (U : (φ ⁻¹ᵁ V).toScheme.Opens))
            (Ideal.map (toFunctions (A := A) V) I ^ m) • ⊤ :
              Submodule Γ((φ ⁻¹ᵁ V).toScheme, (U : (φ ⁻¹ᵁ V).toScheme.Opens))
                Γ(G.restrict (φ ⁻¹ᵁ V).ι, (U : (φ ⁻¹ᵁ V).toScheme.Opens)))) hx ?_ ?_
      · intro a ha y _
        show _ ∈ _
        rw [Scheme.Modules.smul_restrictAppIso_inv_apply]
        exact Submodule.smul_mem_smul (hJ a ha) Submodule.mem_top
      · intro y z hy hz
        show _ ∈ _
        rw [map_add]
        exact Submodule.add_mem _ hy hz
    obtain ⟨y, hy⟩ := (Set.ext_iff.1 (range_idealPowι_app
      (Ideal.map (toFunctions (A := A) V) I) (G.restrict (φ ⁻¹ᵁ V).ι) hU m) _).2 (h2 _ h1)
    change (cokernel.π (idealSumMap (G.restrict (φ ⁻¹ᵁ V).ι)
        (Ideal.map (toFunctions (A := A) V) I ^ m))).app (U : (φ ⁻¹ᵁ V).toScheme.Opens)
      ((G.restrictAppIso (φ ⁻¹ᵁ V).ι U).inv
        ((idealPowι I G m).app ((φ ⁻¹ᵁ V).ι ''ᵁ (U : (φ ⁻¹ᵁ V).toScheme.Opens)) s)) = 0
    rw [← hy, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, kernel.condition,
      Scheme.Modules.Hom.zero_app]
    rfl
  exact ⟨kernel.lift _ _ hf, kernel.lift_ι _ _ _⟩
end GlobalTheory.CompanionTheory.GE.FormalShift
