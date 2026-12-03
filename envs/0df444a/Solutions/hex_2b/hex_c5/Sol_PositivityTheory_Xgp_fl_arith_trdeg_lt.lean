-- Prove2me | solution 1 for PositivityTheory.Xgp.fl_arith.trdeg_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T23:01:47.41529+00:00
-- url     : https://prove2.me/submissions/582753dd-efd2-4ad8-98b5-b1e7a810bdf7

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_50.hex_84.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFlArith
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fl_arith
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter GroundTheory.Heights₂.Heights.CoordinateConeArithVar FlagArithVar
namespace PositivityTheory.Xgp.fl_arith
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] (L' L : Subfield Ω) (h : L' ≤ L) (t : Ω) (ht : t ∈ L)
    (σ : ℕ → Ω →+* Ω) (hσ : ∀ n, ∀ x ∈ L', σ n x = x) (hinj : Function.Injective fun n => σ n t) (D : ℕ)
    (hD : Algebra.trdeg ℤ L = (D : Cardinal)) : ∃ d < D, Algebra.trdeg ℤ L' = (d : Cardinal) := by
  letI : Algebra L' L := (Subfield.inclusion h).toAlgebra
  haveI : IsScalarTower ℤ L' L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  haveI : FaithfulSMul ℤ L' := (faithfulSMul_iff_algebraMap_injective ℤ L').mpr Int.cast_injective
  haveI : FaithfulSMul L' L := (faithfulSMul_iff_algebraMap_injective L' L).mpr (algebraMap L' L).injective
  haveI : Algebra.Transcendental L' L := by
    refine ⟨⟨t, ht⟩, ?_⟩
    rintro ⟨p, hp0, hp⟩
    have h1 : Polynomial.eval₂ L'.subtype t p = 0 := by
      have := congrArg L.subtype hp
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at this
      exact this
    have h2 : ∀ n, (p.map L'.subtype).IsRoot (σ n t) := fun n => by
      have := congrArg (σ n) h1
      rw [Polynomial.hom_eval₂, map_zero] at this
      have e : (σ n).comp L'.subtype = L'.subtype := RingHom.ext fun x => hσ n x x.2
      rw [e] at this
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact this
    refine Polynomial.map_ne_zero (f := L'.subtype) hp0 (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
    exact Set.infinite_of_injective_forall_mem hinj h2
  have hadd := trdeg_add_eq ℤ L' (A := L)
  have hpos := trdeg_pos L' L
  rw [hD] at hadd
  have hfin : Algebra.trdeg ℤ L' < Cardinal.aleph0 :=
    (le_self_add.trans hadd.le).trans_lt (Cardinal.natCast_lt_aleph0)
  have hfin2 : Algebra.trdeg L' L < Cardinal.aleph0 :=
    (le_add_self.trans hadd.le).trans_lt (Cardinal.natCast_lt_aleph0)
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 hfin
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.1 hfin2
  rw [he] at hpos
  rw [hd, he] at hadd
  refine ⟨d, ?_, hd⟩
  have a1 : d + e = D := by exact_mod_cast hadd
  have a2 : 0 < e := by exact_mod_cast hpos
  omega
end PositivityTheory.Xgp.fl_arith
