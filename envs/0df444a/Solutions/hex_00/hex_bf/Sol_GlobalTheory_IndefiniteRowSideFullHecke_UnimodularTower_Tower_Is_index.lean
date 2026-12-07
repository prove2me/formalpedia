-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower.Tower.Is.index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:57:10.749549+00:00
-- url     : https://prove2.me/submissions/9247f05b-b128-45a0-9a8d-078ed015729e

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_6e.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_UnimodularTower
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChainOnto
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {c : Com D} {u : D.what₂.Word}
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower
namespace Tower.Is
theorem _root_.solution {T : HSp D} {top : RowOn T} {ρ j : ℕ} {N : Node c u ρ j} {t : Tower c u top ρ j N} (h : t.Is) :
    j + 2 * ρ + 2 = D.R.m := by
  induction h with
  | last e _ he => have := he.idx; omega
  | step _ _ _ _ _ _ ih => omega
end Tower.Is
end GlobalTheory.IndefiniteRowSideFullHecke.UnimodularTower
