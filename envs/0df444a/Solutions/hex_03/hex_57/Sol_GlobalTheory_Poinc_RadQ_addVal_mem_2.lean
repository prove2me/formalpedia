-- Prove2me | solution 2 for GlobalTheory.Poinc.RadQ.addVal_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:40:10.114513+00:00
-- url     : https://prove2.me/submissions/f0f110bb-f826-4443-9838-f47522581c89

import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastVectorUniqueInClassModStatement
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierMonomialMemRadicalExtendedMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.RadQ
open IsDiscreteValuationRing
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
theorem _root_.solution (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R) (h0 : x ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ addVal R x = r := by
  have hne : addVal R x ≠ ⊤ := fun h => h0 (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨r, ?_, hr.symm⟩
  by_contra hlt
  have hr0 : r = 0 := by omega
  subst hr0
  have hu : IsUnit x := IsDiscreteValuationRing.addVal_eq_zero_iff.mp (by rw [← hr]; simp)
  exact (IsLocalRing.mem_maximalIdeal x).mp hx hu
