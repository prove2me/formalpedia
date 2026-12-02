-- Prove2me | solution 1 for GlobalTheory.ZH.TestMap.iSup_comb_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:38:26.849655+00:00
-- url     : https://prove2.me/submissions/233a6155-c806-4461-9752-a83aaeb1a7f4

import Mathlib
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByWeightZeroStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTestModelToClosure
import Theorems.hex_04.hex_a1.Thm_GlobalTheory_ZH_TestMap_mem_iSup_comb
import Theorems.hex_7b.hex_43.Thm_GlobalTheory_ZH_TestMap_isLocalHom_j
import Theorems.hex_74.hex_7f.Thm_GlobalTheory_ZH_TestMap_injective_j
import Theorems.hex_90.hex_b4.Thm_GlobalTheory_ZH_TestMap_crd_generic
import Theorems.hex_3e.hex_8b.Thm_GlobalTheory_ZH_TestMap_crd_special
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a0.hex_6e.Thm_GlobalTheory_ZJ_kb_isAlgClosed_and_conj
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestMap
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
variable {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (t : ρ.GeoTest p y₀)
namespace GlobalTheory.ZH.TestMap
theorem _root_.solution [ArithBase o Ω] (hL : GlobalTheory.UT.LL) (hS : S.Big) (hb : t.b.det ≠ 0)
    {m : Matrix S.J S.J t.u.V} (hm : IsUnit m.det) : ⨆ i, nonzeroLocus (comb t.u.G.hom t.σ (m i)) = ⊤ := by
  haveI : IsAlgClosed (kb p) := (GlobalTheory.ZJ.kb_isAlgClosed_and_conj p).1
  haveI := smooth t
  haveI := isLocalHom_j t.u
  refine top_unique fun x _ => ?_
  by_cases hx : (t.u.G.hom x).asIdeal = ⊥
  · refine mem_iSup_comb hm _ (crd_generic t hL hb) ⟨IsLocalRing.closedPoint _, PrimeSpectrum.ext ?_⟩
    rw [hx]
    change Ideal.comap _ (IsLocalRing.maximalIdeal _) = _
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact Ideal.comap_bot_of_injective _ (injective_j t.u)
  · refine mem_iSup_comb hm _ (crd_special t hL hS)
      ⟨IsLocalRing.closedPoint _, (IsLocalRing.comap_closedPoint
        ((IsLocalRing.residue (OO p)).comp t.u.j)).trans (PrimeSpectrum.ext ?_)⟩
    exact (IsLocalRing.eq_maximalIdeal
      (Ring.DimensionLEOne.maximalOfPrime hx (t.u.G.hom x).isPrime)).symm
end GlobalTheory.ZH.TestMap
