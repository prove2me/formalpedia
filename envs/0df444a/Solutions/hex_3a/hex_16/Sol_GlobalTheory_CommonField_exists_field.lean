-- Prove2me | solution 1 for GlobalTheory.CommonField.exists_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:28:14.104791+00:00
-- url     : https://prove2.me/submissions/2b3ab584-d971-4f0a-aa3c-634cd06c4dd4

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivativeClosure
import Definitions.hex_b8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivBaseChange
import Definitions.hex_81.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllipticCurveLatticeBaseChangeStable
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivDescendsToNumberField
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_CommonField_Curve_isTangent
import Theorems.hex_b5.hex_f6.Thm_GlobalTheory_CommonField_multipliers_fg
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_95.hex_ad.Thm_GlobalTheory_EllipticHom_multiplier_iff_exists_hom
import Theorems.hex_56.hex_03.Thm_GlobalTheory_HomDerivative_hom_derivative_closure
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a3.hex_50.Thm_GlobalTheory_hom_deriv_descends_to_numberField
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.CommonField
namespace GlobalTheory.CommonField
theorem _root_.solution (hU : ThetaUnifAV) (hB : Out.PolBaseChangeSt) {R : Type} [CommRing R]
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] (ρ : R →+* k) {P : Out.PolAV (Sp R)} {v : epsR R ⟶ P.A}
    {Q : Out.PolAV (Sp R)} {t : epsR R ⟶ Q.A} {L L' : (R →+* ℂ) → PeriodPair} (hP : Curve P v L)
    (hQ : Curve Q t L') : ∃ N : IntermediateField ℚ ℂ, FiniteDimensional ℚ N ∧ k ≤ N ∧
      ∀ α : ℂ, (∀ z ∈ (L ((algebraMap k ℂ).comp ρ)).lattice, α * z ∈ (L' ((algebraMap k ℂ).comp ρ)).lattice) →
        DefinedOver ρ P v Q t N α := by
  classical
  have hv := hP.isTangent
  have ht := hQ.isTangent
  set s := (algebraMap k ℂ).comp ρ with hs
  obtain ⟨G, hG⟩ := multipliers_fg (L s) (L' s)

  have key : ∀ α ∈ multipliers (L s) (L' s),
      ∃ K₁ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₁ ∧ DefinedOver ρ P v Q t K₁ α := by
    intro α hα
    have hhom := (EllipticHom.multiplier_iff_exists_hom hU hB R P Q v t s (L s) (L' s) α hP.1 hQ.1 hv ht
      (hP.2.2.2 s) (hQ.2.2.2 s)).1 hα
    obtain ⟨K₁, hk, a, hK, ha, hh⟩ :=
      hom_deriv_descends_to_numberField hU hB R P Q v t k ρ α inferInstance hv hQ.2.2.1 hhom
    exact ⟨K₁, hK, hk, a, ha, hh⟩
  choose! K hK hD using key
  have hGm : ∀ β ∈ G, β ∈ multipliers (L s) (L' s) := fun β hβ => hG ▸ Submodule.subset_span hβ
  have : ∀ β : G, FiniteDimensional ℚ (K β) := fun β => hK β (hGm β β.2)

  let N : IntermediateField ℚ ℂ := k ⊔ ⨆ β : G, K β
  have hkN : k ≤ N := le_sup_left
  refine ⟨N, inferInstance, hkN, ?_⟩
  intro α hα
  let S : Set N := {a | HomOf ((IntermediateField.inclusion hkN).toRingHom.comp ρ) P v Q t a}
  let T : AddSubgroup ℂ := (AddSubgroup.closure S).map (algebraMap N ℂ).toAddMonoidHom
  have hGT : ∀ β ∈ G, β ∈ T := by
    intro β hβ
    have hKN : K β ≤ N := le_sup_of_le_right (le_iSup (fun (j : G) => K j) ⟨β, hβ⟩)
    obtain ⟨_, a, ha, hh⟩ := (hD β (hGm β hβ)).mono hB hKN
    exact ⟨a, AddSubgroup.subset_closure hh, ha⟩
  have hspan : multipliers (L s) (L' s) ≤ T.toIntSubmodule := by
    rw [← hG, Submodule.span_le]
    exact hGT
  obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.1 (hspan hα)
  exact ⟨hkN, a, rfl, HomDerivative.hom_derivative_closure hB R P Q v t N _ S ht (fun _ hb => hb) a ha⟩
end GlobalTheory.CommonField
