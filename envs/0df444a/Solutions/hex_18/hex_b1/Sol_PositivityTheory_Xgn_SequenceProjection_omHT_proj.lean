-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceProjection.omHT_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:31:58.298136+00:00
-- url     : https://prove2.me/submissions/66d2bc9d-c7eb-489c-868b-9aad6dd62f6e

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Definitions.hex_3a.hex_26.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceProjectionExists
import Theorems.hex_b8.hex_d7.Thm_P2M_PositivityTheory_Xgn_SequenceProjection_om__stable_eb4021c2527a
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_ec.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigQuot_le_eigSp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceProjection
open GlobalTheory.CompanionTheory.Ar.HT
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  (D : HTChart A K c p R N V)
namespace PositivityTheory.Xgn.SequenceProjection
theorem _root_.solution (σ : E →+* K) (hσ : ∀ k, ∃ a : A, algebraMap A K a = σ (dualInt E k))
    [Module.Projective A D.om'] : Module.Projective A (D.omHT σ) := by
  have hle : D.omHT σ ≤ D.om' := by
    rintro _ ⟨x, hx, rfl⟩
    change eigProj D.ρΩ σ x ∈ D.om'
    simp only [eigProj, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    obtain ⟨a, ha⟩ := hσ k
    rw [← ha, algebraMap_smul]
    exact D.om'.smul_mem a (om'_stable D _ hx)
  refine Module.Projective.of_split (Submodule.inclusion hle)
    (((eigProj D.ρΩ σ).restrictScalars A).restrict (p := D.om') (q := D.omHT σ) fun x hx => ⟨x, hx, rfl⟩) ?_
  ext z
  exact LatBasic.eigProj_of_mem (LatBasic.eigQuot_le_eigSp D.ρΩ σ D.om' z.2)
end PositivityTheory.Xgn.SequenceProjection
