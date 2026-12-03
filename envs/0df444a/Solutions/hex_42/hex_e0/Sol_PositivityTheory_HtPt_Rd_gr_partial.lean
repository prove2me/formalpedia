-- Prove2me | solution 1 for PositivityTheory.HtPt.Rd.gr_partial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:32:54.579704+00:00
-- url     : https://prove2.me/submissions/4504e78e-b32c-4e9c-9472-bbef2fe84be0

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_ae.hex_23.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdFlag
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
import Definitions.hex_6e.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ProdIccFin
import Definitions.hex_f0.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RcFlag
import Definitions.hex_b2.hex_e7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdFlagFin
import Theorems.hex_63.hex_5a.Thm_PositivityTheory_HtPt_Rb_fund_ex
import Theorems.hex_8b.hex_bb.Thm_PositivityTheory_HtPt_Rc_om_split
import Theorems.hex_00.hex_12.Thm_PositivityTheory_HtPt_Rc_om_step
import Theorems.hex_72.hex_45.Thm_PositivityTheory_HtPt_Rc_step
import Theorems.hex_0c.hex_9b.Thm_PositivityTheory_HtPt_Rc_subquo
import Theorems.hex_eb.hex_c7.Thm_PositivityTheory_HtPt_Rd_gr_partial_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd
namespace PositivityTheory.HtPt.Rd
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (n : ℕ) (b : Module.Basis (Fin n) F N), ∀ (χ : MulChar F R) (s : Fin n → NNReal), (∀ i : Fin n, HasLen v R (OmType (stepOrder AA.carrier (flagSub b i) (b i)) χ) (s i)) → HasLen v R (OmType AA.carrier χ) (∏ i, s i) → ∀ j : ℕ, HasLen v R (OmType (AA.carrier.map (LinearMap.funLeft R C (Subtype.val : flagSub b j → N))) χ) (∏ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), s i) :=
  gr_partial_of @PositivityTheory.HtPt.Rb.fund_ex @PositivityTheory.HtPt.Rc.subquo @PositivityTheory.HtPt.Rc.step
    @PositivityTheory.HtPt.Rc.om_split @PositivityTheory.HtPt.Rc.om_step
end PositivityTheory.HtPt.Rd
