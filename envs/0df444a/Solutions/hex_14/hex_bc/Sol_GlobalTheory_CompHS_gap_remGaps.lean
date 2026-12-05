-- Prove2me | solution 1 for GlobalTheory.CompHS.gap_remGaps
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:18:45.982358+00:00
-- url     : https://prove2.me/submissions/cd2b1e6a-0549-425c-841c-e13dd365888d

import Mathlib
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LeastOrderBoundOfOrdTieTriv
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.HilbertSamuel
open GlobalTheory.AllWt (Psi secZ exOf wtOf cuspOn latOn normOn petOn GoodOn suppOn LiesOn LiesOff)
open GlobalTheory.FlagMod (FlagCover FlagModel Frames frX ev)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open GlobalTheory.CompHt (hodgeWt uPrime)
variable {N : ℕ}
theorem solution (a : ℕ) {n : ℤ} (hn : 0 < n) (v : Fin N → ℤ) (k : ℕ) :
    0 ≤ gap (remGaps a n v) k ∧ gap (remGaps a n v) k < n := by
  unfold GlobalTheory.CompHS.gap
  split_ifs with h
  · simp only [GlobalTheory.CompHS.remGaps, GlobalTheory.CompHS.ofGaps, Finset.sum_range_succ]
    have e : ∀ x : ℤ, x - n * (x / n) = x % n := fun x => by rw [Int.emod_def]
    simp only [e]
    constructor
    · have := Int.emod_nonneg (gap v k) hn.ne'
      linarith
    · have := Int.emod_lt_of_pos (gap v k) hn
      linarith
  · exact ⟨le_rfl, hn⟩
