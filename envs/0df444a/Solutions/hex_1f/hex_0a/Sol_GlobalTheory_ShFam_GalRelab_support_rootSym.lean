-- Prove2me | solution 1 for GlobalTheory.ShFam.GalRelab.support_rootSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:47:27.739935+00:00
-- url     : https://prove2.me/submissions/d5cce6bc-20eb-4cfb-b1ee-7daf6db4643d

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ab.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTwistCompatibleModelStatement
import Definitions.hex_d1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTwistLevelModelStatement
import Definitions.hex_6f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMetsRoot
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open CategoryTheory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalRelab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
namespace GlobalTheory.ShFam.GalRelab
theorem _root_.solution (a : ℕ → Bool) (R : Option ℝ) (τ : E →+* ℂ) (i : ℕ) :
    ∀ b ∈ (GlobalTheory.ShFam.Pad.rootSym Dw a R τ i).support, b.2.2.isLeft = true ∧ b.2.1 = R := by
  intro b hb
  unfold GlobalTheory.ShFam.Pad.rootSym at hb
  split_ifs at hb <;>
    · have := Finsupp.support_single_subset hb
      rw [Finset.mem_singleton] at this
      subst this
      exact ⟨rfl, rfl⟩
end GlobalTheory.ShFam.GalRelab
