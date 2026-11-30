-- Prove2me | Definitions.hex_73.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniformisationOfComplexConjugateKeyDatum
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniformisationOfComplexConjugateKeyDatum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:18:22.666999+00:00
-- url     : https://prove2.me/theorems/730dce7b-3d96-51e7-a519-4a987b2fdd6c
-- title:
--   Exists Uniformisation Of Complex Conjugate Key Datum
-- statement:
--   Definitions and structural lemmas for Exists Uniformisation Of Complex Conjugate Key Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsUniformisationOfComplexConjugateKeyDatum.lean

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieBasisCoordinatesBijectiveTangent
import Definitions.hex_7d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsPolFibreOfKeyPB
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
namespace GlobalTheory.ConjUnif
open GlobalTheory.ArchMetricCompare
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left} {g : ℕ}
theorem le_pull_id (x : Sp ℂ ⟶ A.left) (j : (L.pull (𝟙 A.left)).ι) :
    ⊤ ≤ x ⁻¹ᵁ (L.pull (𝟙 A.left)).U j ↔ ⊤ ≤ x ⁻¹ᵁ L.U (j PUnit.unit) := by
  rw [le_pull_iff, Category.comp_id]
def pullId (u : HolUnif A L g) : HolUnif A (L.pull (𝟙 A.left)) g where
  ex := u.ex
  ex_add := u.ex_add
  ex_onto := u.ex_onto
  Λ := u.Λ
  ker := u.ker
  discrete := u.discrete
  full := u.full
  hol := u.hol
  fr j := u.fr (j PUnit.unit)
  fr_hol j := by
    have e : {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ (L.pull (𝟙 A.left)).U j} = {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U (j PUnit.unit)} :=
      Set.ext fun z => le_pull_id _ j
    rw [e]
    exact u.fr_hol _
  fr_ne j z hz := u.fr_ne _ z ((le_pull_id _ j).1 hz)
  fr_compat j j' z hz := by
    obtain ⟨hj, hj'⟩ := (top_le_preimage_inf _ _ _).1 hz
    rw [val_pull_g L _ _ j j' hz, u.fr_compat _ _ z
      ((top_le_preimage_inf _ _ _).2 ⟨(le_pull_id _ j).1 hj, (le_pull_id _ j').1 hj'⟩)]
    congr 2
variable {ψ : A'.left ⟶ A.left} (h : IsGrpPullback A' A cj ψ)
theorem cj_le (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) (j : (L.pull ψ).ι) :
    ⊤ ≤ (cjPt h x).left ⁻¹ᵁ (L.pull ψ).U j ↔ ⊤ ≤ x.left ⁻¹ᵁ L.U (j PUnit.unit) := by
  refine (le_pull_iff L _ _ j).trans ?_
  rw [cjPt_comp]
  exact le_cj_iff _ _
def conjPull (u : HolUnif A L g) : HolUnif A' (L.pull ψ) g where
  ex := (cjUnif h (pullId u)).ex
  ex_add := (cjUnif h (pullId u)).ex_add
  ex_onto := (cjUnif h (pullId u)).ex_onto
  Λ := (cjUnif h (pullId u)).Λ
  ker := (cjUnif h (pullId u)).ker
  discrete := (cjUnif h (pullId u)).discrete
  full := (cjUnif h (pullId u)).full
  hol := (cjUnif h (pullId u)).hol
  fr j z := star (u.fr (j PUnit.unit) (star z))
  fr_hol j := by
    have e : {z | ⊤ ≤ ((cjUnif h (pullId u)).ex z).left ⁻¹ᵁ (L.pull ψ).U j} =
        {z | star z ∈ {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U (j PUnit.unit)}} :=
      Set.ext fun z => cj_le h _ j
    rw [e]
    exact differentiableOn_star (u.hol _ 0).1 (u.fr_hol _)
  fr_ne j z hz := star_ne_zero.2 (u.fr_ne _ _ ((cj_le h _ j).1 hz))
  fr_compat j j' z hz := by
    obtain ⟨hj, hj'⟩ := (top_le_preimage_inf _ _ _).1 hz
    have hm := (top_le_preimage_inf _ _ _).2 ⟨(cj_le h _ j).1 hj, (cj_le h _ j').1 hj'⟩
    rw [val_pull_g L _ _ j j' hz, u.fr_compat _ _ _ hm, star_mul']
    congr 1
    exact ((congrArg (fun x => valAt' x _ _) (cjPt_comp h (u.ex (star z)))).trans (val_cj _ _ _)).symm
end GlobalTheory.ConjUnif


