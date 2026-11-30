-- Prove2me | Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T12:31:59.584816+00:00
-- url     : https://prove2.me/theorems/67564eb1-5fe5-5d42-bf73-5461971177e9
-- title:
--   Fin Part
-- statement:
--   Definitions and structural lemmas for Fin Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinPart.lean

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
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
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
namespace GlobalTheory.LieRead
def lnGrP (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K] {g : ℕ} (j : K →+* ℂ_[p])
    (L : Submodule (𝓞 K) (Fin g → K)) (k : Fin g) : ℝ :=
  Real.log (sInf {r : ℝ | ∃ c : Fin g → ℂ_[p], c k ≠ 0 ∧ (∀ i, k < i → c i = 0) ∧
    (∃ (n : ℕ) (a : Fin n → ℂ_[p]) (v : Fin n → Fin g → K), (∀ m, ‖a m‖ ≤ 1) ∧ (∀ m, v m ∈ L) ∧
      c = ∑ m, a m • fun i => j (v m i)) ∧ r = ‖c k‖⁻¹})
open Classical in

def finPart {K : Type} [Field K] [NumberField K] {g : ℕ} (L : Submodule (𝓞 K) (Fin g → K)) : ℝ :=
  ∑ᶠ p : ℕ, if hp : p.Prime then (haveI : Fact p.Prime := ⟨hp⟩; ∑ᶠ j : K →+* ℂ_[p], ∑ k, lnGrP p j L k) else 0
def adelSum {K : Type} [Field K] [NumberField K] {g : ℕ} (h : HermFam K (Fin g → K))
    (L : Submodule (𝓞 K) (Fin g → K)) : ℝ :=
  finPart L + (1 / 2) * ∑ σ : K →+* ℂ, Real.log (h.gram σ fun k => Pi.single k 1).det.re
end GlobalTheory.LieRead
end


