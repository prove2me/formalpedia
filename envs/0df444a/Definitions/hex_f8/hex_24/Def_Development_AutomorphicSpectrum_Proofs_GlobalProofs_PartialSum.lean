-- Prove2me | Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:53:24.056728+00:00
-- url     : https://prove2.me/theorems/f8244a24-470c-4ca1-b5fa-3e2c882ef23d
-- title:
--   Partial Sum
-- statement:
--   Definitions and structural lemmas for Partial Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialSum.lean

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
def fd {r : ℕ} (i : Fin r) (g : (Fin r → ℕ) → ℂ) : (Fin r → ℕ) → ℂ :=
  fun m => g (m + Pi.single i 1) - g m
def DL {r : ℕ} (cs : List (Fin r)) (g : (Fin r → ℕ) → ℂ) : (Fin r → ℕ) → ℂ := cs.foldr fd g
def fdR {r : ℕ} (i : Fin r) (G : (Fin r → ℝ) → ℂ) : (Fin r → ℝ) → ℂ :=
  fun x => G (x + Pi.single i 1) - G x
def DLR {r : ℕ} (cs : List (Fin r)) (G : (Fin r → ℝ) → ℂ) : (Fin r → ℝ) → ℂ := cs.foldr fdR G
def GoodAt (l : ℕ) {r : ℕ} (i : Fin r) (v : (Fin r → ℕ) → ℚ) : Prop :=
  (∀ m, v (m + (Pi.single i l : Fin r → ℕ)) = v m) ∧
    ∀ m, ∑ e ∈ Finset.range l, v (m + (Pi.single i e : Fin r → ℕ)) = 0
def BddW {r : ℕ} (v : (Fin r → ℕ) → ℚ) : Prop := ∃ C : ℝ, ∀ m, |(v m : ℝ)| ≤ C
def partialSum {r : ℕ} (i : Fin r) (v : (Fin r → ℕ) → ℚ) (m : Fin r → ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m i), v (Function.update m i k)
def meanP (l : ℕ) {r : ℕ} (i : Fin r) (v : (Fin r → ℕ) → ℚ) (m : Fin r → ℕ) : ℚ :=
  (∑ k ∈ Finset.range l, partialSum i v (Function.update m i k)) / l
def Aop (l : ℕ) {r : ℕ} (i : Fin r) (v : (Fin r → ℕ) → ℚ) (m : Fin r → ℕ) : ℚ :=
  partialSum i v (m + Pi.single i 1) - meanP l i v m
def Bop (l : ℕ) {r : ℕ} (i : Fin r) (v : (Fin r → ℕ) → ℚ) (m : Fin r → ℕ) : ℚ :=
  if m i = 0 then meanP l i v m else 0
def linF {ι : Type} {r : ℕ} (a : ι → Fin r → ℝ) (b : ι → ℝ) (j : ι) (x : Fin r → ℝ) : ℝ :=
  b j + ∑ i, a j i * x i
def Fr {ι : Type} [Fintype ι] {r : ℕ} (a : ι → Fin r → ℝ) (b : ι → ℝ) (s : ℂ) (β : ι → ℕ) (x : Fin r → ℝ) : ℂ :=
  ∏ j, ((linF a b j x : ℝ) : ℂ) ^ (-s - (β j : ℂ))
def sizeE {r : ℕ} (x : Fin r → ℝ) : ℝ := 1 + ∑ i, x i
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel


