-- Prove2me | Definitions.hex_db.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundarySquareLeviReal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundarySquareLeviReal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:26:09.814075+00:00
-- url     : https://prove2.me/theorems/db68cedd-5db1-5f21-b847-6a6323dad203
-- title:
--   Boundary Square Levi Real
-- statement:
--   Definitions and structural lemmas for Boundary Square Levi Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundarySquareLeviReal.lean

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
namespace GlobalTheory.CompanionTheory.KPChains
open GlobalTheory.CompanionTheory.RealMult (cp Pair2)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq cp_jacobi sum_cp)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
def cstL (i j k : Lt n) : ℂ := if k.1 = xor i.1 j.1 then cp i.2 j.2 k.2 else 0
def ttL (i j k : Lt n) : ℂ :=
  if i.2.1.2 = j.2.1.1 ∧ k.1 = xor i.1 j.1 ∧ k.2.1.1 = i.2.1.1 ∧ k.2.1.2 = j.2.1.2 then 1 else 0
def IsClosedL (S : Lt n → Prop) : Prop :=
  ∀ l m k : Lt n, S l → S m → l.2.1.2 = m.2.1.1 → k.1 = xor l.1 m.1 → k.2.1 = (l.2.1.1, m.2.1.2) → S k
section Ring
variable {R : Type} [Ring R] [Algebra ℂ R]
open Classical in

def partA (S : Lt n → Prop) (X an : Lt n → R) : R := ∑ l, if S l then X l * an l else 0
open Classical in

def partB (S : Lt n → Prop) (an cr : Lt n → R) : R :=
  ∑ l : Lt n, ∑ m : Lt n, ∑ k : Lt n,
    if S l ∧ S m ∧ l.2.1.2 = m.2.1.1 ∧ k.1 = xor l.1 m.1 ∧ k.2.1.1 = l.2.1.1 ∧ k.2.1.2 = m.2.1.2 then
      cr k * an m * an l else 0
end Ring
section Chains
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Chains
end GlobalTheory.CompanionTheory.KPChains


