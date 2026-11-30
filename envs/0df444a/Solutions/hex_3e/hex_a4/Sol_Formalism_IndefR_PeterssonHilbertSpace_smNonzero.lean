-- Prove2me | solution 1 for Formalism.IndefR.PeterssonHilbertSpace.smNonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:14.546371+00:00
-- url     : https://prove2.me/submissions/46f2e142-071a-4756-8225-ea50606b1b57

import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_c8.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_Garding
import Definitions.hex_bc.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_DenseWeakVectors
import Definitions.hex_43.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselDerivatives_ExpSup
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Theorems.hex_80.hex_ff.Thm_Formalism_IndefR_PeterssonHilbertSpace_sm_transfer
import Theorems.hex_8c.hex_23.Thm_Formalism_IndefR_PeterssonHilbertSpace_sm_exists_smoothJ_ne
import Theorems.hex_c1.hex_8d.Thm_Formalism_IndefR_PeterssonHilbertSpace_sm_isURepOn_bridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.PeterssonHilbertSpace
theorem _root_.solution (M : DSModel V S) : SmNonzero M := by
  intro τ
  obtain ⟨hc, hnt, hU, -⟩ := M.ds τ
  have := hc
  have := hnt
  obtain ⟨w, hw0, hws⟩ := sm_exists_smoothJ_ne (M.ε τ) (M.σ τ) (sm_isURepOn_bridge (M.ε τ) (M.σ τ) hU)
  have hsv : SmoothVec (lieAt V τ) (M.rep τ) w :=
    sm_transfer (M.ε τ) (M.σ τ) (M.fr τ) _ (M.fr_unit τ) (M.fr_gram τ) (lieAt V τ) (fun X hX => hX) w hws
  refine ⟨⟨w, Submodule.subset_span hsv⟩, ?_⟩
  intro h
  exact hw0 (congrArg Subtype.val h)
end Formalism.IndefR.PeterssonHilbertSpace
