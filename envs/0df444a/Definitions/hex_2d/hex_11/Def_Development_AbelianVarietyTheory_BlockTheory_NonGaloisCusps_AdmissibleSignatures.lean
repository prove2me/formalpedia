-- Prove2me | Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_AdmissibleSignatures
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_AdmissibleSignatures
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:48:57.99323+00:00
-- url     : https://prove2.me/theorems/2d11c8cb-72f3-5c72-b5cf-396f28132d87
-- title:
--   Admissible Signatures
-- statement:
--   Definitions and structural lemmas for Admissible Signatures, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/AdmissibleSignatures.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleSignatures
open GlobalTheory.BK PowerSeries
structure Admissible (l e N η H : ℕ) (Sig : Finset (ZMod e)) (U : Finset ℤ) : Prop where
  frob_mem : ∀ c ∈ Sig, (l : ZMod e) * c ∈ Sig
  zero_mem_Sig : (0 : ZMod e) ∈ Sig
  card_Sig : Sig.card ≤ N
  two_le : 2 ≤ N
  range_U : ∀ i ∈ U, -(η : ℤ) ≤ i ∧ i ≤ (H : ℤ)
  zero_mem_U : (0 : ℤ) ∈ U
  card_U : U.card ≤ N + 1
  one_le : 1 ≤ η
  lt : η < H
  large : 40 * (H * N ^ 2 + N ^ 3) < l
def cOne (l : ℕ) {e : ℕ} (η : ℕ) (Sig : Finset (ZMod e)) : ℕ := η * (maxPeriod l Sig + 1)
def ZetaBound : Prop :=
  ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
    (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
    [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
    (N η H : ℕ) (Sig : Finset (ZMod e)) (U : Finset ℤ), Admissible l e N η H Sig U →
    ∀ D : BKDat O K l e a ι η H, D.IsOfType (Sig : Set (ZMod e)) (U : Set ℤ) →
    ∀ y' ∈ D.Y', ∀ m ∈ D.Minv, D.Mon (y' + D.phi m) = 0 →
      (l : K) ^ cOne l η Sig • D.zeta (y' + D.phi m) ∈ D.MM
section Basic₂
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
  {D : BKDat O K l e a ι η H}
omit [NeZero e]
end Basic₂
end GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleSignatures


