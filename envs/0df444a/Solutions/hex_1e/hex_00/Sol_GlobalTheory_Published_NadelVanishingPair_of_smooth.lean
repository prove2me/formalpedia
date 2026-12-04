-- Prove2me | solution 1 for GlobalTheory.Published.NadelVanishingPair.of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:11.418593+00:00
-- url     : https://prove2.me/submissions/5bad8856-8be2-4f48-baaf-862ccd3a7769

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Theorems.hex_4f.hex_64.Thm_GlobalTheory_Discrepancy_isLogCanonicalMultiple_canonical
import Theorems.hex_73.hex_26.Thm_GlobalTheory_Discrepancy_isEffQDiv_qWeil
import Theorems.hex_45.hex_fb.Thm_GlobalTheory_ProjVar_Var_IsCurve_deg_nsmul
import Theorems.hex_01.hex_0f.Thm_GlobalTheory_ProjVar_Var_isNormalScheme


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Discrepancy
namespace GlobalTheory.Published
namespace NadelVanishingPair
theorem _root_.solution (h : NadelVanishingPair) (Y : ProjVar.Var ℂ) (N D M : Y.Dv)
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hD : Y.Eff D) (hM : Y.nef M) (hM' : Y.big M)
    (e : ∀ C, Y.IsCurve C → (Y.deg C N : ℚ) =
      Y.deg C (canonical Y.str Y.dim) + Y.deg C D / m + Y.deg C M / r) :
    ∃ J : Y.X.IdealSheafData, (∀ x, x ∈ J.support ↔ ¬ KltAt Y.str Y.dim (qWeil D m) x) ∧
      ∀ i, 0 < i → Subsingleton (coh (twist (idealModule J) (Y.lb N)) i) := by
  haveI := Y.isNormalScheme
  refine h Y.X Y.str Y.dim Y.isProjOver Y.topologicalKrullDim_eq _ _ m _ r _ (isLB_toLB N)
    (isEffQDiv_qWeil hD m) hm (isLogCanonicalMultiple_canonical Y.topologicalKrullDim_eq D hm) hr
    hM hM' fun C hC => ?_
  have hC' := (Y.isCurve_iff C).2 hC
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  change (Y.deg C N : ℚ) = Y.deg C (m • canonical Y.str Y.dim + D) / m + Y.deg C M / r
  rw [e C hC', hC'.deg_add, hC'.deg_nsmul]
  push_cast
  field_simp
end NadelVanishingPair
end GlobalTheory.Published
