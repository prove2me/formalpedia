-- Prove2me | solution 1 for GlobalTheory.XCharBF.HatCoord.pair_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:02:00.972766+00:00
-- url     : https://prove2.me/submissions/526847be-0cab-4441-b743-68fca4a5acd5

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselVertexLatticeSplitsAlongWitt
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAA
import Theorems.hex_c8.hex_f2.Thm_GlobalTheory_MonoBes_antiDiagonalEpsilonGram_mulVec_of_rev_ne
import Theorems.hex_2a.hex_30.Thm_GlobalTheory_MonoBes_auxiliaryVectors_pairing_eq_antiDiagonal_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.XCharBF
noncomputable section
open GlobalTheory GlobalTheory.XCharBF GlobalTheory.XCharBF.HatCoord
open GlobalTheory.MonoBes
open scoped Pointwise
variable {D : D7}
variable {A B B₀ : HSp D} {c ρ : ℕ}
namespace GlobalTheory.XCharBF.HatCoord
theorem _root_.solution (a : HermitianOrthogonalExtensionData A B c (-1)) (Λ : Lat A) (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)
    (j : Fin c) (hj : j.rev ≠ j) {y : Fin B.rank → D.host.E} (hy : y ∈ a.lat Λ 𝔟) :
    ((a.aᴴ * B.gram) *ᵥ y) j ∈ 𝔟 j.rev := by
  obtain ⟨y₀, -, u, hu, rfl⟩ := hy
  rw [auxiliaryVectors_pairing_eq_antiDiagonal_gram, antiDiagonalEpsilonGram_mulVec_of_rev_ne _ _ _ hj]
  exact hu _
end GlobalTheory.XCharBF.HatCoord
