-- Prove2me | solution 1 for P2M_GlobalTheory_CMTorsionTangent_eventually_valAt__24fb728cfd3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:04.602674+00:00
-- url     : https://prove2.me/submissions/4d4469bc-4b7d-4198-9b2e-8521e7b81b60

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_10.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealValDifferentEqOne
import Theorems.hex_6f.hex_05.Thm_GlobalTheory_CMTorsionTangent_top_le_comp_chartY
import Theorems.hex_2f.hex_5a.Thm_GlobalTheory_CMTorsionTangent_evalPt_chart
import Theorems.hex_b4.hex_0c.Thm_GlobalTheory_CMTorsionTangent_eventually_pt_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory.CMTorsion
open GlobalTheory.WeierstrassCurve (scheme toSpec mapHom)
noncomputable section
open GlobalTheory GlobalTheory.CMTorsionTangent
open Filter Topology
open GlobalTheory.WeierstrassCurve (ptHom OriginRing originEval originZ originW chartY coordOpen originPolynomial)
open GlobalTheory.TangentOrigin (evalPt evalPt_res evalPt_spMap_comp fstC)
variable {Λ : PeriodPair} {Ω : ℂ}
namespace GlobalTheory.CMTorsionTangent
theorem _root_.solution (hΩ : Ω ≠ 0) (G : Γ(scheme (curve Λ Ω), coordOpen (curve Λ Ω) 1)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ⊤ ≤ pt Λ Ω t ⁻¹ᵁ coordOpen (curve Λ Ω) 1 ∧
      valAt' (pt Λ Ω t) _ G = locEval Λ Ω t (chartVal G) := by
  filter_upwards [eventually_pt_eq (Λ := Λ) hΩ] with t ⟨h, e⟩
  have key : ∀ (x : Sp ℂ ⟶ scheme (curve Λ Ω)), x = spMap (originEval (curve Λ Ω) (RingHom.id ℂ) _ _ h) ≫
      chartY (curve Λ Ω) → ⊤ ≤ x ⁻¹ᵁ coordOpen (curve Λ Ω) 1 ∧ valAt' x _ G = locEval Λ Ω t (chartVal G) := by
    rintro _ rfl
    refine ⟨top_le_comp_chartY _, ?_⟩
    rw [GlobalTheory.TangentOrigin.valAt'_eq_evalPt _ _ (top_le_comp_chartY _), evalPt_chart, locEval, dif_pos h]
  exact key _ e
end GlobalTheory.CMTorsionTangent
