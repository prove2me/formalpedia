-- Prove2me | solution 1 for GlobalTheory.TUniq.exists_common_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:52:39.835462+00:00
-- url     : https://prove2.me/submissions/87f4053f-84fc-43c1-a832-9f557abb0eba

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordOfRatio
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemIdealOfOfDense
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinates
import Definitions.hex_49.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbedding
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_29.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgClosedJoinOfMemRange
import Definitions.hex_fb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfCompat
import Definitions.hex_f0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixGeometricTorsion
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibres
import Theorems.hex_89.hex_48.Thm_GlobalTheory_TUniq_emb_shrink
import Theorems.hex_f5.hex_de.Thm_GlobalTheory_ThetaLocal_exists_hasTh
import Theorems.hex_d6.hex_3e.Thm_GlobalTheory_ZM_EmbedLocal_exists_emb_projRep
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TUniq
open ReciprocityTheory.ChartRestriction.G.Out
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.TUniq
theorem _root_.solution (h₁ : Laws) (h₂ : Laws2) (t t' : TObj g (N' ^ 2) J b s) {m : ℕ} (h2 : 2 ≤ m)
    (hm : m ^ 2 ∣ N') (ho : Odd N') (p : S) : ∃ (R : Type) (_ : CommRing R) (x : Sp R ⟶ S) (σ : _) (σ' : _),
      IsOpenImmersion x ∧ p ∈ Set.range x ∧ t.Emb m (Over.mk x) σ ∧ t'.Emb m (Over.mk x) σ' ∧
      ProjRep (idealOf (fst (Over.mk x) t.A).left _ σ (𝟙 _)) (fst (Over.mk x) t.A).left _ σ ∧
      ProjRep (idealOf (fst (Over.mk x) t'.A).left _ σ' (𝟙 _)) (fst (Over.mk x) t'.A).left _ σ' := by
  have one : ∀ t : TObj g (N' ^ 2) J b s, ∃ (R : Type) (_ : CommRing R) (x : Sp R ⟶ S) (σ : _),
      IsOpenImmersion x ∧ p ∈ Set.range x ∧ t.Emb m (Over.mk x) σ ∧
      ProjRep (idealOf (fst (Over.mk x) t.A).left _ σ (𝟙 _)) (fst (Over.mk x) t.A).left _ σ := fun t => by
    obtain ⟨R, _, x, v, hx, ⟨q, rfl⟩, H⟩ := GlobalTheory.ThetaLocal.exists_hasTh h₁ h₂ o g N' J b S s t ho p
    obtain ⟨R', _, φ, σ, hφ, ⟨q', rfl⟩, H₁, H₂⟩ := GlobalTheory.ZM.EmbedLocal.exists_emb_projRep h₁ h₂ o g N' J b S s t m R x v hm h2 H q
    exact ⟨R', inferInstance, spMap φ ≫ x, σ, inferInstance, ⟨q', rfl⟩, H₁, H₂⟩
  obtain ⟨R, _, x, σ, hx, hp, H, P⟩ := one t
  obtain ⟨R', _, x', σ', hx', hp', H', P'⟩ := one t'
  obtain ⟨Q, y, hy, hq, hr⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := x.opensRange ⊓ x'.opensRange) (x := p) ⟨hp, hp'⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift x y fun z hz => (hr hz).1)
  obtain ⟨φ', hφ'⟩ := Spec.map_surjective (IsOpenImmersion.lift x' y fun z hz => (hr hz).2)
  obtain ⟨τ, a, c⟩ := emb_shrink h₂ (x' := (y : Sp Q ⟶ S)) φ.hom
    ((congrArg (· ≫ x) hφ).trans (IsOpenImmersion.lift_fac _ _ _)) H P
  obtain ⟨τ', a', c'⟩ := emb_shrink h₂ (x' := (y : Sp Q ⟶ S)) φ'.hom
    ((congrArg (· ≫ x') hφ').trans (IsOpenImmersion.lift_fac _ _ _)) H' P'
  exact ⟨Q, inferInstance, y, τ, τ', hy, hq, a, a', c, c'⟩
end GlobalTheory.TUniq
