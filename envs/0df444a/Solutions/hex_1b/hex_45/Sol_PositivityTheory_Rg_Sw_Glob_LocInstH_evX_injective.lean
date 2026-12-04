-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.LocInstH.evX_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:05:30.312747+00:00
-- url     : https://prove2.me/submissions/e2610272-ecb3-4e43-a0e0-b6424b57d85d

import Definitions.hex_4e.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstA
import Definitions.hex_55.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInst
import Theorems.hex_07.hex_7a.Thm_PositivityTheory_Rg_Sw_Glob_LocInstH_ofRe_toRe
import Theorems.hex_dd.hex_d7.Thm_PositivityTheory_Rg_Sw_Glob_LocInstH_evX_eq_eval_toRe
import Theorems.hex_e6.hex_35.Thm_PositivityTheory_Rg_Sw_Glob_LocInstH_eq_zero_of_eval_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.LocInstH
open MvPolynomial
namespace PositivityTheory.Rg.Sw.Glob.LocInstH
theorem _root_.solution {m n : ℕ} {P Q : PX m n} (h : ∀ u, evX P u = evX Q u) : P = Q := by
  have h0 : toRe m n (P - Q) = 0 := by
    apply eq_zero_of_eval_real
    intro y
    rw [← evX_eq_eval_toRe]
    have := h (fun a i => (y (a, i, false) : ℂ) + Complex.I * (y (a, i, true) : ℂ))
    unfold evX at this ⊢
    rw [map_sub, this, sub_self]
  rw [← sub_eq_zero, ← ofRe_toRe (P - Q), h0, map_zero]
end PositivityTheory.Rg.Sw.Glob.LocInstH
