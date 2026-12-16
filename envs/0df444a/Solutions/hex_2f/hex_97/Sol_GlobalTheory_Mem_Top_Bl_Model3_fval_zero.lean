-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.Model3.fval_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:24.654262+00:00
-- url     : https://prove2.me/submissions/6a4558d8-1842-4c50-8121-05fdb9b2f6d3

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ad.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemNonzeroPlacesOfResidueChar
import Theorems.hex_07.hex_64.Thm_GlobalTheory_Mem_Top_Bl_Model3_fvalP_eq
import Theorems.hex_f4.hex_31.Thm_GlobalTheory_Mem_Top_Bl_Model3_fk_zero
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
namespace GlobalTheory.Mem.Top.Bl.Model3
theorem _root_.solution (t : RowsT K w Z Wt p0) (L : SizeData₂ (w.D Z)) (hL : L.sc = K.s) (v : B.places.Pl) (hv : v ∉ Wt)
    (j : Fin B.R.m) : Fval L (j.1 + 1) v = 0 := by
  unfold Fval
  rw [fvalP_eq, hL]
  exact fk_zero t v hv j
end GlobalTheory.Mem.Top.Bl.Model3
