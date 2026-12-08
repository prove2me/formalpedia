-- Prove2me | Definitions.hex_a6.hex_9e.Def_ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_Szpiro_v2
-- name    : ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_Szpiro_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:52.717484+00:00
-- url     : https://prove2.me/theorems/a69e03d6-5d99-5423-9dde-02b145dd51ca
-- title:
--   Effective Szpiro type bound for forms
-- statement:
--   The statement that there is a computable function such that a degree $d \ge 3$ homogeneous form over a number field with good reduction outside $S$ can be rescaled and transformed to have coefficient heights bounded by an exponential-type expression in the field degree and the size of $S$.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:49

import Mathlib
import Definitions.hex_cb.hex_ac.Def_ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_cond_v2
import Definitions.hex_02.hex_7a.Def_ShafarevichVarieties_SmoothHypersurfaces_Quantitative_GoodReduction_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace SmoothHypersurfaces.EffectiveCase

def Szpiro : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K), F.IsHomogeneous d →
  (∀ v ∉ S, Quantitative.GoodReduction v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
    Height.logHeight₁ ((C (a : K) * subst g.val F).coeff α) ≤ (2 * finrank ℚ K) ^ G (n + d) * cond S


