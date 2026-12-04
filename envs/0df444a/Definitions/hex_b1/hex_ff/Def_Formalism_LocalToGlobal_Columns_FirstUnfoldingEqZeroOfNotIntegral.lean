-- Prove2me | Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
-- name    : Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:22:05.483887+00:00
-- url     : https://prove2.me/theorems/b1ff32e1-89aa-57ad-8e4d-d2d94a64dde7
-- title:
--   First Unfolding Eq Zero Of Not Integral
-- statement:
--   Definitions and structural lemmas for First Unfolding Eq Zero Of Not Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Arith
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Arith
section Entries
variable {k : Type} [CommRing k]
end Entries
def ocbD (n' n l s : ℕ) : ℕ := (s - n' + 1) - (if l < n then 0 else l - n + 1)
section EntE
variable {E : Type} [Field E] [NumberField E]
end EntE
section Main
variable {E K L : Type} [Field E] [NumberField E] [Field K] [CharZero K] [Field L] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
def ocbXInt (P : HeightOneSpectrum (𝓞 E)) {n' n : ℕ} (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) : Prop :=
  ∀ l s, l < n → s < n' → IntAt P (Loc.atN (xj (Loc.eN E n' s)) l)
def ocbXRed (P : HeightOneSpectrum (𝓞 E)) {n' n : ℕ} (xj : (Fin n' → E) →ₗ[E] (Fin n → E))
    (xbj : (Fin n' → 𝓞 E ⧸ P.asIdeal) →ₗ[𝓞 E ⧸ P.asIdeal] (Fin n → 𝓞 E ⧸ P.asIdeal)) : Prop :=
  ∀ l s, l < n → s < n' → Loc.atN (xbj (Loc.eN _ n' s)) l = redP P (Loc.atN (xj (Loc.eN E n' s)) l)
def ocbExp (n' c n : ℕ) : ℕ := ∑ f : Loc.FC n' (c + 1) n c, (ocbD n' n f.1.1.1 f.1.2.1 - 1)
end Main
end Formalism.L2.Col


