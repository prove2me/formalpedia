-- Prove2me | solution 1 for LateralTheory.E.StalkOfAlgebra.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:28.358432+00:00
-- url     : https://prove2.me/submissions/86f5bb40-8463-4a46-96a9-7c10a3065d97

import Definitions.hex_c4.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmooth1Of
import Definitions.hex_82.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkOfAlgOf
import Theorems.hex_29.hex_ce.Thm_LateralTheory_E_StalkOfAlgebra_stalk_of_smoothAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.StalkOfAlgebra
namespace LateralTheory.E.StalkOfAlgebra
theorem _root_.solution (hA : LateralTheory.E.SpreadingOutSmoothness.LeafAlgDescend) (k : Type) [Field k] (Ω : Type) [Field Ω]
    [Algebra k Ω] (R : Subalgebra k Ω) {C : Scheme.{0}} {A : CommRingCat.{0}} (φ : CommRingCat.of R ⟶ A)
    (c : C ⟶ Sp Ω) (v : C ⟶ Spec A) [LocallyOfFinitePresentation (Spec.map φ)] (hs : Smooth c)
    (hv : IsPullback v c (Spec.map φ) (toR R)) (y : C) : v y ∈ (Spec.map φ).smoothLocus := by
  letI : Algebra R A := φ.hom.toAlgebra
  have hfp0 : φ.hom.FinitePresentation :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation) (φ := φ)).mp inferInstance
  have hfp : Algebra.FinitePresentation R A := hfp0
  have hpo := (CommRingCat.isPushout_tensorProduct R Ω A)
  have hφ : CommRingCat.ofHom (algebraMap R A) = φ := rfl
  rw [hφ] at hpo
  have hstd := (isPullback_SpecMap_of_isPushout _ _ _ _ hpo).flip
  let e := hv.isoIsPullback _ _ hstd
  have h1 : e.hom ≫ Spec.map (CommRingCat.ofHom (S := Ω ⊗[R] A) Algebra.TensorProduct.includeRight.toRingHom) = v :=
    hv.isoIsPullback_hom_fst _ _ hstd
  have h2 : e.hom ≫ Spec.map (CommRingCat.ofHom (S := Ω ⊗[R] A) Algebra.TensorProduct.includeLeftRingHom) = c :=
    hv.isoIsPullback_hom_snd _ _ hstd
  haveI := hs
  have hsm : Smooth (Spec.map (CommRingCat.ofHom (S := Ω ⊗[R] A) Algebra.TensorProduct.includeLeftRingHom)) := by
    have : Spec.map (CommRingCat.ofHom (S := Ω ⊗[R] A) Algebra.TensorProduct.includeLeftRingHom) = e.inv ≫ c := by
      rw [← h2, Iso.inv_hom_id_assoc]
    rw [this]; infer_instance
  have hrs := (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom (S := Ω ⊗[R] A) Algebra.TensorProduct.includeLeftRingHom)).mp hsm
  have hinc : (Algebra.TensorProduct.includeLeftRingHom : Ω →+* Ω ⊗[R] A) = algebraMap Ω (Ω ⊗[R] A) := by
    ext x; rfl
  have hsA : Algebra.Smooth Ω (Ω ⊗[R] A) := by
    rw [← RingHom.smooth_algebraMap, ← hinc]; exact hrs
  have key := hA k Ω R A hfp hsA (e.hom y)
  rw [← h1, Scheme.Hom.comp_apply]
  exact stalk_of_smoothAt φ _ key
end LateralTheory.E.StalkOfAlgebra
