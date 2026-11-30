-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.one_tmul_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:35:24.505448+00:00
-- url     : https://prove2.me/submissions/010e6543-60c0-4af0-a4e6-a53c99de4a6f

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {A A' : CommRingCat.{0}}
    [Algebra R A] {p : A ⟶ A'} {q : CommRingCat.of K ⟶ A'}
    (h : IsPushout (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (algebraMap R K)) p q)
    (T : Set A) (x : A) (hx : p.hom x ∈ Subring.closure (Set.range q.hom ∪ p.hom '' T)) :
    (1 ⊗ₜ[R] x : K ⊗[R] A) ∈
      (Algebra.TensorProduct.map (AlgHom.id R K) (Algebra.adjoin R T).val).range := by
  let θ : A' ⟶ CommRingCat.of (K ⊗[R] A) := h.desc
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := A)).toRingHom)
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := K) (B := A)).toRingHom) (by
      ext r
      exact ((Algebra.TensorProduct.includeRight (R := R) (A := K) (B := A)).commutes r).trans
        ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := K) (B := A)).commutes r).symm)
  have hp : ∀ y, θ.hom (p.hom y) = (1 ⊗ₜ[R] y : K ⊗[R] A) := fun y =>
    congrArg (fun k : A ⟶ CommRingCat.of (K ⊗[R] A) => k.hom y) (h.inl_desc _ _ _ : p ≫ θ = _)
  have hq : ∀ y, θ.hom (q.hom y) = (y ⊗ₜ[R] 1 : K ⊗[R] A) := fun y =>
    congrArg (fun k : CommRingCat.of K ⟶ CommRingCat.of (K ⊗[R] A) => k.hom y) (h.inr_desc _ _ _ : q ≫ θ = _)
  rw [← hp]
  refine (Subring.closure_le (t := (Algebra.TensorProduct.map (AlgHom.id R K)
    (Algebra.adjoin R T).val).range.toSubring.comap θ.hom)).2 ?_ hx
  rintro _ (⟨y, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact ⟨y ⊗ₜ 1, (hq y).symm⟩
  · exact ⟨1 ⊗ₜ ⟨y, Algebra.subset_adjoin hy⟩, (hp y).symm⟩
end GlobalTheory.ZJ.GenericInv
