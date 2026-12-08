-- Prove2me | Definitions.hex_c4.hex_7c.Def_ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_Count
-- name    : ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_Count
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:30.739323+00:00
-- url     : https://prove2.me/theorems/c47cb7ef-fd1e-5fe3-a37a-365980f7a33b
-- title:
--   Counting forms with good reduction
-- statement:
--   The statement that there is a computable function such that the forms of given degree with good reduction outside $S$ are, up to scaling and linear change of variables, contained in a finite set of size at most an exponential bound.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:54

import Mathlib
import Definitions.hex_a6.hex_9e.Def_ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_Szpiro_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace SmoothHypersurfaces.EffectiveCase

def Count : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (MvPolynomial (Fin n) K),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ G (n + d) * cond S) ∧ ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d →
    (∀ v ∉ S, Quantitative.GoodReduction v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), C (a : K) * subst g.val F ∈ T


