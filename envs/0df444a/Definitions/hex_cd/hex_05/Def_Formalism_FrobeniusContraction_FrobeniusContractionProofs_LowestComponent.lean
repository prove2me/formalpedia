-- Prove2me | Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
-- name    : Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T17:55:46.163707+00:00
-- url     : https://prove2.me/theorems/cd051998-25ce-5135-b75e-ae7dd3a414be
-- title:
--   Lowest Component
-- statement:
--   Definitions and structural lemmas for Lowest Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/LowestComponent.lean

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
namespace Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
def V (k : Type) [Field k] (m : ℤ) : LaurentSeries k := HahnSeries.single m 1
section Psi
variable {ℓ : ℕ} (P : PsiData k ℓ)
def ψ₁ : k := (P.ψ (vv k)).coeff 0
def Φ (m : ℤ) : LaurentSeries k := P.φ (V k m)
end Psi
section Gam
variable {ℓ : ℕ} (P : PsiData k ℓ)
def κ (b : ℤ) : k := if (ℓ : ℤ) ∣ b then -(P.c₀ / ψ₁ P) else (b : k) * P.c₀
def cb (ℓ : ℕ) (b : ℤ) : ℤ := if (ℓ : ℤ) ∣ b then b + 2 else b + 1
variable {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
def Gam (x : Fin n → LaurentSeries k) : Fin n → LaurentSeries k :=
  fun m => ∑ j, P.γ (x j) * P.φ (g j m)
def Eg (x : Fin n → LaurentSeries k) (m : Fin n) : LaurentSeries k :=
  ∑ j, P.γ (x j) * P.φ (g j m - if j = m then 1 else 0)
end Gam
section Main
variable {ℓ : ℕ} (P : PsiData k ℓ) {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
def XS (b : ℤ) (x : Fin n → LaurentSeries k) : Prop := ∀ j, Ord b (x j) ∧ P.ψ (x j) = 0
variable (hg : ∀ i j, Ord 1 (g i j - if i = j then 1 else 0))
include hg
end Main
end Formalism.WachCohomologyFacts.LaurentOrder


