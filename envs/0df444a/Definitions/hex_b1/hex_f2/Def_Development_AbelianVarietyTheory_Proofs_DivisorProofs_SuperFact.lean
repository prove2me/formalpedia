-- Prove2me | Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:32:42.046179+00:00
-- url     : https://prove2.me/theorems/b1f226b1-7f72-5ad7-bde6-17b996ad507d
-- title:
--   Super Fact
-- statement:
--   Definitions and structural lemmas for Super Fact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperFact.lean

import Mathlib
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly
namespace GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] {N : ℕ}
abbrev FormPol (ι : Type) (N : ℕ) : Type := MvPolynomial (ι × Fin N × Fin N) ℝ
def rootForm (x : ι × Fin N) : FormPol ι N :=
  ∑ a : Fin N, (if a < x.2 then X (x.1, a, x.2) else 0) - ∑ b : Fin N, (if x.2 < b then X (x.1, x.2, b) else 0)
def toForm (P : Pol ι N) : FormPol ι N := aeval rootForm P
def volExp : (ι × Fin N × Fin N) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => if p.2.1 < p.2.2 then 1 else 0
def superFact (N : ℕ) : ℕ := ∏ k ∈ Finset.range N, k.factorial
def formDeg (ω : FormPol ι N) : ℝ := ω.coeff volExp / (superFact N : ℝ) ^ Fintype.card ι
def bcForm (τ : ι) : FormPol ι N := ∑ a : Fin N, ∑ b : Fin N, if a < b then X (τ, a, b) else 0
def blkForm (j : ℕ) (τ : ι) : FormPol ι N :=
  ∑ a : Fin N, ∑ b : Fin N, if a < b ∧ ((b : ℕ) < j ∨ j ≤ (a : ℕ)) then X (τ, a, b) else 0
end GlobalTheory.FlagForm


