-- Prove2me | Definitions.hex_6f.hex_fb.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SSteinTPf
-- name    : Development_EtaleCohomology_CyclotomicDiscriminants_SSteinTPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:27.945791+00:00
-- url     : https://prove2.me/theorems/6ffbb415-57a1-5ab5-b9e4-9f963174889a
-- title:
--   SStein TPf
-- statement:
--   Definitions and structural lemmas for SStein TPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SSteinTPf.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain FractionalIdeal Matrix
open scoped nonZeroDivisors
namespace LateralTheory.Q.SSteinT
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
variable {J : Type} [Fintype J] [DecidableEq J]
def Lat (𝔞 : J → HeightOneSpectrum R →₀ ℤ) (x : J → K) : Prop :=
  ∀ j P, P.valuation K (x j) ≤ WithZero.exp (-𝔞 j P)
def Rel (𝔞 𝔟 : J → HeightOneSpectrum R →₀ ℤ) (β : K) : Prop :=
  ∃ M : Matrix J J K, M.det = β ∧ ∀ x : J → K, Lat 𝔞 x ↔ Lat 𝔟 (M *ᵥ x)
end LateralTheory.Q.SSteinT


