-- Prove2me | Definitions.hex_bc.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_RationalRankMinkowski
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_RationalRankMinkowski
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:40:57.011635+00:00
-- url     : https://prove2.me/theorems/bc7512a4-91cb-414c-83c9-cb51e4b556c4
-- title:
--   Rational Rank Minkowski
-- statement:
--   Definitions and structural lemmas for Rational Rank Minkowski, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/RationalRankMinkowski.lean

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.RationalRankMinkowski
open Formalism.BasicNotions Formalism.MainNotions
def minkExp (n p : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), n / (p ^ i * (p - 1))
def minkNum (n : ℕ) : ℕ := ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime, p ^ minkExp n p
def ratRank (D : D7) : ℕ := 2 * D.R.f * D.R.N D.R.m
def DvdMinkowski (D : D7) : Prop := ∀ u, (D.mem u).C.DGam ∣ minkNum (ratRank D)
def SmallPrimes (D : D7) : Prop := ∀ u (p : ℕ), p.Prime → p ∣ (D.mem u).C.DGam → p ≤ ratRank D + 1
def CoprimeAt (D : D7) : Prop :=
  ∀ u, Nat.Coprime (D.mem u).C.DGam D.host.q ∧ Nat.Coprime (D.mem u).C.DGam D.host.d ∧
    (∀ a : Fin 2, Nat.Coprime (D.mem u).C.DGam (D.host.g a)) ∧
    ∀ u', Nat.Coprime (D.mem u).C.DGam (D.mem u').A.T
def StatementAt (D : D7) : Prop := DvdMinkowski D ∧ SmallPrimes D ∧ CoprimeAt D
def CoprimeF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, CoprimeAt (Fm.D x i)
def StatementF {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, StatementAt (Fm.D x i)
example : minkNum 1 = 2 ∧ minkNum 2 = 24 ∧ minkNum 3 = 48 ∧ minkNum 4 = 5760 := by decide
end GlobalTheory.IndefiniteRowSideFullHecke.RationalRankMinkowski
end


