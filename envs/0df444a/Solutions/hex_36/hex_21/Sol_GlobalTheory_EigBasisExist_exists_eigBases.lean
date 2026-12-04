-- Prove2me | solution 1 for GlobalTheory.EigBasisExist.exists_eigBases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:37.050499+00:00
-- url     : https://prove2.me/submissions/355d9b97-b7dc-4222-85d6-7b593c180f37

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
import Definitions.hex_88.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisSignatureExists
import Theorems.hex_56.hex_86.Thm_GlobalTheory_EigBasisExist_exists_eigBasis_of_lieMult
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_dc.hex_dc.Thm_GlobalTheory_LieExt_lieMult_extend_iff
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare
open GlobalTheory GlobalTheory.EigBasisExist
namespace GlobalTheory.EigBasisExist
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (c : Coeff l) (k : Type) [Field k] [NumberField k] (j : c.F →+* k) (o : Obj D l (baseKA l) (spMap j ≫ spMap (IntermediateField.inclusion c.le).toRingHom)) (τ : E →+* ℂ), τ (H.rt : E) = H.rt0 → (∃ x : Fin D.p → (epsR k ⟶ o.t.G), EigenvectorLieDegree.IsEigBasis o.t.act ((EigenvectorLieDegree.embIn c j τ).comp (algebraMap (𝓞 E) E)) x) ∧ ∃ x : Fin D.q → (epsR k ⟶ o.t.G), EigenvectorLieDegree.IsEigBasis o.t.act ((EigenvectorLieDegree.embIn c j (conjEmb τ)).comp (algebraMap (𝓞 E) E)) x := by
  intro E _ _ _ H D l c k _ _ j o τ hτ
  let φ : k →+* AlgebraicClosure k := algebraMap k _
  have := o.t.semi.smooth
  have d := (o.geom (AlgebraicClosure k) (spMap φ)
    (φ.comp (j.comp (IntermediateField.inclusion c.le).toRingHom))
    (by rw [spMap_comp_spMap, spMap_comp_spMap])).1
  have iff : ∀ σ : E →+* ℂ, (φ.comp ((EigenvectorLieDegree.embIn c j σ).comp (algebraMap (𝓞 E) E))) H.rt =
      (φ.comp (j.comp (IntermediateField.inclusion c.le).toRingHom)) (baseKA l).ρ ↔ σ (H.rt : E) = H.rt0 := fun σ =>
    (φ.injective.eq_iff.trans j.injective.eq_iff).trans Subtype.ext_iff
  have ne : conjEmb τ (H.rt : E) ≠ H.rt0 := fun e => by
    have e' : (starRingEnd ℂ) H.rt0 = H.rt0 := by rw [← hτ]; exact e.trans hτ.symm
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 e'
    have h := H.sqrt_neg_disc_sq
    rw [hr] at h
    have h' : r ^ 2 = -(H.d : ℝ) := by exact_mod_cast h
    have : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
    nlinarith [sq_nonneg r]
  exact ⟨exists_eigBasis_of_lieMult _ _ ((LieExt.lieMult_extend_iff φ _ _ _ _).1 ((d _).1 ((iff τ).2 hτ))),
    exists_eigBasis_of_lieMult _ _ ((LieExt.lieMult_extend_iff φ _ _ _ _).1 ((d _).2 fun e => ne ((iff _).1 e)))⟩
end GlobalTheory.EigBasisExist
