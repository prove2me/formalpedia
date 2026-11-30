-- Prove2me | solution 1 for PositivityTheory.HtPt.Ra.smith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:37:44.807219+00:00
-- url     : https://prove2.me/submissions/27171a4d-c05b-439a-ab82-71d4f78f77be

import Definitions.hex_8c.hex_05.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaSmith
import Definitions.hex_ee.hex_a7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaCoord
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_b1.hex_7c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CntCoord
import Theorems.hex_f7.hex_94.Thm_PositivityTheory_HtPt_Ra_smith_of
import Theorems.hex_94.hex_2d.Thm_PositivityTheory_HtPt_Rh_aflat_fg
import Theorems.hex_c0.hex_e8.Thm_PositivityTheory_HtPt_Rh_afquot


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
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra
namespace PositivityTheory.HtPt.Ra
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (AA : HopfOrder (C := C) R (ι → ZMod p)), ∃ (Λ : Matrix ι ι R) (ε : ι → R), IsUnit Λ.det ∧ afLat p AA.carrier = Submodule.span R (Set.range fun j => ε j • Λ j) ∧ (∀ j, v (p : C) ≤ v (algebraMap R C (ε j)) ^ (p - 1)) ∧ HasLen v R (AFQuot p AA.carrier) (∏ j, v (algebraMap R C (ε j))) :=
  smith_of PositivityTheory.HtPt.Rh.aflat_fg PositivityTheory.HtPt.Rh.afquot
end PositivityTheory.HtPt.Ra
