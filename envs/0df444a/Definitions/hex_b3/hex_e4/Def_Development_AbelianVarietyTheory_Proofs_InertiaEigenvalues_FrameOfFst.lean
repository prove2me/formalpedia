-- Prove2me | Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:14:44.770261+00:00
-- url     : https://prove2.me/theorems/b3e407eb-1c7f-524a-871b-86a315b9d431
-- title:
--   Frame Of Fst
-- statement:
--   Definitions and structural lemmas for Frame Of Fst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameOfFst.lean

import Mathlib
import Definitions.hex_4f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DblApply
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SWLagTerms
variable {D : D7}
def blk (W : HSp D) (g : Matrix (Fin (W.rank + W.rank)) (Fin (W.rank + W.rank)) D.host.E) :
    Matrix (Fin W.rank ⊕ Fin W.rank) (Fin W.rank ⊕ Fin W.rank) D.host.E :=
  g.submatrix finSumFinEquiv finSumFinEquiv
def hAdj (W : HSp D) (M : Matrix (Fin W.rank) (Fin W.rank) D.host.E) : Matrix (Fin W.rank) (Fin W.rank) D.host.E :=
  (HSpace.gram W)⁻¹ * (M.map star)ᵀ * HSpace.gram W
def frameOf (W : HSp D) (g : Matrix (Fin (W.rank + W.rank)) (Fin (W.rank + W.rank)) D.host.E) :
    Matrix (Fin W.rank) (Fin W.rank) D.host.E × Matrix (Fin W.rank) (Fin W.rank) D.host.E :=
  (hAdj W ((blk W g).toBlocks₂₂ - (blk W g).toBlocks₁₂), hAdj W ((blk W g).toBlocks₁₁ - (blk W g).toBlocks₂₁))
end GlobalTheory.SWLagTerms
end


