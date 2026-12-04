-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramFrame.exists_comp_eq_of_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:45:53.312074+00:00
-- url     : https://prove2.me/submissions/5ad1940d-21f9-4bd1-abe3-e13c87147702

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_19.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarised
import Definitions.hex_61.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPoint
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
import Definitions.hex_28.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCompactificationInteriorPoint
import Theorems.hex_6d.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramFrame_generates_of_mono
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_4f.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_isDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
open Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramFrame
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramFrame
theorem _root_.solution {O F : Type} [CommRing O] [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (β : O →+* F)
    (hm : Mono (spMap β)) (g : O →+* ℂ) (hk : ∀ a, β a = 0 → g a = 0) : ∃ g' : F →+* ℂ, g'.comp β = g := by
  have hgen := generates_of_mono β hm
  let R := O ⧸ RingHom.ker β
  let i : R →+* F := RingHom.kerLift β
  have hi : Function.Injective i := RingHom.kerLift_injective β
  let gb : R →+* ℂ := Ideal.Quotient.lift (RingHom.ker β) g fun a ha => hk a ha
  haveI : IsDomain R := hi.isDomain i
  letI : Algebra R F := i.toAlgebra
  have hinj : Function.Injective gb := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hZ : IsAlgebraic ℤ (algebraMap R F x) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic _)
    have hxa : IsAlgebraic ℤ x := (isAlgebraic_algebraMap_iff hi).1 hZ
    refine Ideal.comap_ne_bot_of_algebraic_mem hx0 hx hxa ?_
    have e : Ideal.comap (algebraMap ℤ R) (RingHom.ker gb) = RingHom.ker (gb.comp (algebraMap ℤ R)) :=
      RingHom.comap_ker _ _
    rw [e, (RingHom.injective_iff_ker_eq_bot _).1]
    have e2 : gb.comp (algebraMap ℤ R) = Int.castRingHom ℂ := RingHom.ext_int _ _
    rw [e2]
    exact Int.cast_injective
  haveI : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 hi
  haveI : IsFractionRing R F := IsFractionRing.of_field R F fun x => by
    obtain ⟨p, q, hq, hx⟩ := hgen x
    refine ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, ?_⟩
    show x = β p / β q
    rw [eq_div_iff hq, hx]
  refine ⟨IsFractionRing.lift hinj, ?_⟩
  ext a
  have : (IsFractionRing.lift hinj : F →+* ℂ) (algebraMap R F (Ideal.Quotient.mk _ a)) = gb (Ideal.Quotient.mk _ a) :=
    IsFractionRing.lift_algebraMap hinj _
  exact this
end GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramFrame
