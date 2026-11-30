-- Prove2me | Definitions.hex_23.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_InhConj
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_InhConj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:29:10.75224+00:00
-- url     : https://prove2.me/theorems/23247764-4976-48ef-9311-375e25d48a03
-- title:
--   Inh Conj
-- statement:
--   Definitions and structural lemmas for Inh Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/InhConj.lean

import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_cf.hex_20.Thm_GroundTheory_FunctionField_Place_finite_ord_ne_zero
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_25.hex_91.Thm_GroundTheory_FunctionField_Place_valuation_eq_exp_neg_ord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
namespace PositivityTheory.HtPt.Cc
open GroundTheory.FunctionField in

def ffCurve (k K : Type) [Field k] [Field K] [Algebra k K] [IsFunctionField k K] : ACurve K where
  I := Place k K
  v := fun v => v.valuation
  w := fun v => v.deg
  fin := fun x hx => (Place.finite_ord_ne_zero (k := k) x).subset fun v hv h0 => hv (by
    rw [v.valuation_eq_exp_neg_ord hx, h0]; simp)
  prod := fun x _ => by
    have h := Divisor.deg_divisor (k := k) x
    rw [Divisor.deg_apply, Finsupp.sum] at h
    have e : ∀ v : Place k K, (v.deg : ℤ) * WithZero.log (v.valuation x) =
        -((divisor x : Divisor k K) v * v.deg) := fun v => by
      rw [divisor_apply, Place.ord]; ring
    simp only [e]
    rw [finsum_neg_distrib, finsum_eq_sum_of_support_subset (s := (divisor x : Divisor k K).support), h, neg_zero]
    intro v hv
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    exact fun h0 => hv (by simp only [h0, zero_mul])
end PositivityTheory.HtPt.Cc


