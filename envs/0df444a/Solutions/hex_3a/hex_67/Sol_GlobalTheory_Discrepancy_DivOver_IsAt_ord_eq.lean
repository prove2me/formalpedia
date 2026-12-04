-- Prove2me | solution 1 for GlobalTheory.Discrepancy.DivOver.IsAt.ord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:36:10.319533+00:00
-- url     : https://prove2.me/submissions/6bb36821-b170-45bf-88c3-96f12797bacb

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Theorems.hex_1f.hex_4a.Thm_GlobalTheory_Discrepancy_DivOver_IsAt_coheight_eq_one
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a3.hex_b5.Thm_GlobalTheory_exists_eq_unit_mul_zpow
import Theorems.hex_de.hex_bd.Thm_GlobalTheory_ordTop_vw_of_ne_zero
import Theorems.hex_8b.hex_a6.Thm_GlobalTheory_ordTop_vw_unit_mul_zpow
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh
open GlobalTheory GlobalTheory.Discrepancy
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
attribute [instance] DivOver.dvr
open GlobalTheory.Discrepancy.DivOver
variable {p : X ⟶ Sp k} {E : DivOver p} {n : ℕ} {x z : X}
namespace GlobalTheory.Discrepancy.DivOver
namespace IsAt
theorem _root_.solution [IsLocallyNoetherian X] (h : E.IsAt z) (g : X.functionFieldˣ) :
    E.ord g = Scheme.ord (g : X.functionField) z := by
  haveI : IsDiscreteValuationRing (X.presheaf.stalk z) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing h.equiv.symm
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk z)
  obtain ⟨m, u, e⟩ := exists_eq_unit_mul_zpow ht g.ne_zero
  have h1 := ordTop_vw_unit_mul_zpow (F := X.functionField) ht u m
  have h2 := ordTop_vw_unit_mul_zpow (F := X.functionField) (ht.map h.equiv)
    (Units.map h.equiv.toMonoidHom u) m
  rw [← e, ordTop_vw_of_ne_zero _ g.ne_zero, WithTop.coe_inj] at h1
  replace h2 : ordTop_vw E.ring (g : X.functionField) = m := e ▸ h2
  rw [ordTop_vw_of_ne_zero _ g.ne_zero, WithTop.coe_inj] at h2
  refine h2.trans ((Scheme.ord_eq_iff h.coheight_eq_one g.ne_zero).2 ?_).symm
  rw [← h1]
  exact (WithZero.exp_log ((map_ne_zero _).2 g.ne_zero)).symm
end IsAt
end GlobalTheory.Discrepancy.DivOver
