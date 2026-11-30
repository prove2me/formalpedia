-- Prove2me | Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:32:43.54225+00:00
-- url     : https://prove2.me/theorems/202743e6-c26f-4a48-90fd-36f7318235b5
-- title:
--   Log Cond Le Three
-- statement:
--   Definitions and structural lemmas for Log Cond Le Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LogCondLeThree.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_1f.hex_c3.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ExplicitFormulaErrorOfHostConditions
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory NumberField
def NormOne (d M p : ℕ) : Prop := ∃ π : ℤ × ℤ, π.1 ^ 2 + (d : ℤ) * π.2 ^ 2 = 4 * (p : ℤ) ∧ Arith.CongOne M π
def ModRow (s : Scale) (N d : ℕ) : Prop :=
  d.Prime ∧ d % 4 = 3 ∧ 100 ≤ d ∧ 0 < N ∧ d ∣ N ∧ Real.log N ≤ 3 * s.x ^ (s.eps / 5) * Real.log s.x ^ 2
def RealBox {φ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), H.IsCharE χ → GlobalTheoryTheory.IsRealChar χ → (H.q ∣ N ∨ H.d ∣ N) →
    ∀ β : ℝ, 1 - 1 / 400 < β → β < 1 → DirichletCharacter.LFunction χ β ≠ 0
def QDChoice : Prop :=
  ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ C5 x0 : ℝ, 0 < C5 ∧ ∀ x ≥ x0, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * x ^ (2 + 8 * eps) →
    ∃ q d : ℕ, Rowq x eps n q d ∧ QDq x eps C5 q d ∧ Boxq x eps q d
def ThinChoice : Prop :=
  ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ c : ℝ, 0 < c ∧ ∀ Co : ℝ, ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks) (H : Host R),
    s.eps = eps → x0 ≤ s.x → RankVal s R → (R.o : ℝ) ≤ Co → (H.QS : ℝ) ≤ Co * R.n →
    Real.log ((H.QS : ℝ) * H.q * H.d) ≤ 3 * s.x ^ (s.eps / 5) * Real.log s.x ^ 2 → RealBox H.toHostRaw → ThinOK s c H
open Classical in

def NormPrimes : Prop :=
  ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks) (N d : ℕ), s.eps = eps → x0 ≤ s.x → RankVal s R →
    ModRow s N d →
    (((R.k : ℝ) * s.b) ^ 8) ^ ((9 : ℝ) / 10) ≤ (((Finset.range (⌊2 * ((R.k : ℝ) * s.b) ^ 8⌋₊ + 1)).filter (fun g : ℕ =>
      g.Prime ∧ ((R.k : ℝ) * s.b) ^ 8 ≤ (g : ℝ) ∧ NormOne d N g)).card : ℝ)
def LevelPrime : Prop :=
  ∀ eps c : ℝ, 0 < eps → eps < 1 / 52 → 0 < c → ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks) (N d g0 g1 : ℕ) (Ts : ℝ), s.eps = eps →
    x0 ≤ s.x → RankVal s R → ModRow s N d → 1 ≤ g0 → 1 ≤ g1 → (g0 : ℝ) ≤ s.b ^ 9 → (g1 : ℝ) ≤ s.b ^ 9 → 0 < Ts →
    c * R.m * s.L ≤ Real.log Ts →
    ∃ T : ℕ, T.Prime ∧ Ts ≤ (T : ℝ) ∧ (T : ℝ) ≤ (1 + 1 / ((R.f : ℝ) * R.k)) * Ts ∧ NormOne d (N * (g0 * g1) ^ 2) T
def SmallPrimeOne : Prop := ∃ A : ℝ, 1 ≤ A ∧ ∀ M : ℕ, 2 ≤ M → ∃ p : ℕ, p.Prime ∧ p % M = 1 ∧ (p : ℝ) ≤ (M : ℝ) ^ A
def TopsChoice : Prop :=
  ∀ eps Co : ℝ, 0 < eps → eps < 1 / 52 → ∃ Cb x0 : ℝ, 0 < Cb ∧ ∀ (s : Scale) (R : Ranks) (H : Host R), s.eps = eps → x0 ≤ s.x →
    RankVal s R → s.J ≤ Co → (R.o : ℝ) ≤ Co → ⌊s.x ^ (s.ez / 5)⌋₊ ≤ H.splitBound →
    ∃ TT : Finset (R.A), s.delta1 * R.n / 2 ≤ (TT.card : ℝ) ∧ (TT.card : ℝ) ≤ 2 * s.delta1 * R.n ∧
      BadOK s Cb { H with TT := TT } ∧ R.toFrame.Shares TT (s.x ^ (-1 + s.eps))
open Classical in

def ShareMean : Prop :=
  ∀ eps C8 : ℝ, 0 < eps → eps < 1 / 52 → ∃ K0 : TransportedAlt, ∀ C : FC, Std C → C.Large K0 C.P.CF → ∀ cD ch : ℝ, 0 ≤ cD → ∃ x0 : ℝ,
    ∀ (s : Scale) (R : Ranks) (H : Host R), s.eps = eps → x0 ≤ s.x → RankVal s R → HostVal s C8 H →
      ∀ W : Finset ((R.A → ℤ) × (R.A → ℤ)),
        (∀ w, w ∈ W ↔ (∀ t, t ∉ H.TT → w.1 t = 0 ∧ w.2 t = 0) ∧ WinOK s C.GK H w.1 w.2) →
        ∀ p, Arith.Loc.Cand (baseOf s cD ch H) C.GK (hPH H p) p →
          ∑ w ∈ W, Arith.Loc.Sig (baseOf s cD ch H) (Arith.ins (baseOf s cD ch H) C.GK 1) C.GK w.1 w.2 (hPH H p) p ≤
            (W.card : ℝ) * ((R.m : ℝ) * H.TT.card * s.x ^ (-12 : ℝ))
end GlobalTheory.EX
end


