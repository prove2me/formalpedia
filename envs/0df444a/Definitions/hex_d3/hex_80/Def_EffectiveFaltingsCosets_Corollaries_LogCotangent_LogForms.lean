-- Prove2me | Definitions.hex_d3.hex_80.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:37.088803+00:00
-- url     : https://prove2.me/theorems/d38056ca-c20e-56e1-a6ed-395be7a533e7
-- title:
--   Logarithmic forms on a variety
-- statement:
--   A structure of logarithmic differential forms for polynomials $\rho$, with homogeneous coefficients, boundary sets, and conditions on nonvanishing and radial behaviour.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:117

import Mathlib
import Definitions.hex_a7.hex_a1.Def_EffectiveFaltingsCosets_Arithmetic_AmpleCotangent_Tangent
import Definitions.hex_7c.hex_42.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_Interior
import Definitions.hex_f4.hex_1b.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_logValue_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.AmpleCotangent
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

structure LogForms (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  radial : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior Λ x →
    ∀ a b, x b ≠ 0 → logValue M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), Tangent ρ x y → Interior Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → logValue M (c a b) (Λ b) b x y = logValue M (c a b') (Λ b') b' x y


