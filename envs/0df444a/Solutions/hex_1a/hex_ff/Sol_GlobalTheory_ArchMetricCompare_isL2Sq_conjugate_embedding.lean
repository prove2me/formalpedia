-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.isL2Sq_conjugate_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:45:18.823182+00:00
-- url     : https://prove2.me/submissions/871e6966-734c-4e22-8472-e105606317ea

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_dd.hex_e5.Thm_GlobalTheory_ArchMetricCompare_hermSq_star
import Theorems.hex_ee.hex_4b.Thm_GlobalTheory_ArchMetricCompare_cj_isAH
import Theorems.hex_5f.hex_6a.Thm_GlobalTheory_ArchMetricCompare_measurePreserving_star
import Theorems.hex_e4.hex_9a.Thm_GlobalTheory_ArchMetricCompare_cj_domain
import Theorems.hex_6c.hex_89.Thm_GlobalTheory_ArchMetricCompare_spMap_conjugate
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {ψ : A'.left ⟶ A.left} (h : IsGrpPullback A' A cj ψ)
variable {X : Scheme.{0}} {L : LB X} {φ : A.left ⟶ X} {g : ℕ} (u : HolUnif A (L.pull φ) g)
variable {K₁ : Type} [Field K₁]
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution {P : Out.PolAV (Sp K₁)} {rig : LB.Gen (P.L.pull (eSec P.A))} {σ : K₁ →+* ℂ}
    {s : P.L.Sec} {v : ℝ} (H : IsL2SquareIntegralProblem P rig σ s v) : IsL2SquareIntegralProblem P rig (ComplexEmbedding.conjugate σ) s v := by
  obtain ⟨hr, A, _, φ, u, Hm, χ, θ, Fd, h, hAH, h0, hθ, hF, hv0, hv, hI, rfl⟩ := H
  obtain ⟨A', _, ψ, hc⟩ : ∃ (A' : Over (Sp ℂ)) (_ : GrpObj A') (ψ : A'.left ⟶ A.left), IsGrpPullback A' A cj ψ :=
    ⟨_, _, _, isGrpPullback_pullback A cj⟩
  have me : MeasurableEmbedding (star : (Fin P.g → ℂ) → Fin P.g → ℂ) :=
    (starL' ℝ (A := Fin P.g → ℂ)).toHomeomorph.measurableEmbedding
  have hvol : volume (star ⁻¹' Fd) = volume Fd := measurePreserving_star.measure_preimage_emb me Fd
  refine ⟨hr, _, inferInstance, _, cjUnif hc u, _, _, fun z => star (θ (star z)), star ⁻¹' Fd,
    (hc.comp h).congr (spMap_conjugate σ) rfl, cj_isAH hc u hAH, fun i hi => ?_, fun i z hz => ?_, cj_domain hc u hF,
    hvol ▸ hv0, hvol ▸ hv, ?_, ?_⟩
  · change star (u.fr _ (star 0)) = _
    rw [star_zero, h0 i hi]
    rfl
  · have e := cjPt_comp' (φ := φ) hc (u.ex (star z))
    refine (congrArg (fun x => valAt' x _ _) e).trans ((val_cj _ _ _).trans ?_)
    exact (congrArg star (hθ i (star z) ((le_cj_iff _ _).1 (e ▸ hz)))).trans (star_mul' _ _)
  · simp only [hermSq_star, norm_star]
    exact (measurePreserving_star.integrableOn_comp_preimage me).2 hI
  · simp only [hermSq_star, norm_star, hvol]
    rw [← measurePreserving_star.setIntegral_preimage_emb me]
end GlobalTheory.ArchMetricCompare
