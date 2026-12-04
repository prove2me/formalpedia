-- Prove2me | solution 1 for GlobalTheory.FunObj.SqNum.finite_primes_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:49:54.381639+00:00
-- url     : https://prove2.me/submissions/45df5d5d-9560-4f6a-a963-de73698daa9c

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7e.hex_67.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafHypothesesConst
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.DivisionValues (vw)
open Formalism.PairingDivisionLocalBalance (wt)
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.FunObj.SqNum
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {σ}
namespace GlobalTheory.FunObj.SqNum
theorem _root_.solution {ι : Type} [Finite ι] {n : ι → ℤ → ℕ → ℝ} {u : ι → ℤ}
    (b : ∀ i s, ¬ (1 ≤ s ∧ s ≤ u i) → n i s = 0) (c : ∀ i s, {l | l.Prime ∧ n i s l ≠ 0}.Finite) :
    {l | l.Prime ∧ ∃ i s, n i s l ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun i => (Set.finite_Icc (1 : ℤ) (u i)).biUnion fun s _ => c i s).subset ?_
  rintro l ⟨hl, i, s, h⟩
  refine Set.mem_iUnion.2 ⟨i, Set.mem_biUnion (x := s) (by_contra fun hs => h ?_) ⟨hl, h⟩⟩
  rw [b i s hs]; rfl
end GlobalTheory.FunObj.SqNum
