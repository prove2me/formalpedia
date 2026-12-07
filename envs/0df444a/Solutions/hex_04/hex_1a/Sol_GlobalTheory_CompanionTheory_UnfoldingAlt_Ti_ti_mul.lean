-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:20:58.958154+00:00
-- url     : https://prove2.me/submissions/e7e5b3b5-388d-48c4-be26-6231e2d3b7a8

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (g h : GL (Fin n) R) : ti (g * h) = ti g * ti h := by
  apply Units.ext
  show ((g * h).inv).transpose = g.inv.transpose * h.inv.transpose
  show (h.inv * g.inv).transpose = _
  rw [Matrix.transpose_mul]
end GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
