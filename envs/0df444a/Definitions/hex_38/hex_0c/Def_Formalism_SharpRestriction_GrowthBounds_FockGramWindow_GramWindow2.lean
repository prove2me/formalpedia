-- Prove2me | Definitions.hex_38.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2
-- name    : Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T12:13:19.060104+00:00
-- url     : https://prove2.me/theorems/380c737b-7f8e-5214-b264-f3fc7a7dbc02
-- title:
--   Gram Window2
-- statement:
--   Definitions and structural lemmas for Gram Window2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/GramWindow2.lean

import Definitions.hex_d6.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BejjSmulLeft
import Definitions.hex_f6.hex_bc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_MeanGam
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_44.hex_b8.Def_Formalism_MahlerMeasure_FinalD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset
def GramWindow2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ : Type) (n del h Y0 : ℕ) (k : ℤ) (La0 : ℝ) (t0 : ℕ)
    (Ψ : ℕ → MvPolynomial σ ℚ_[p] → MvPolynomial σ ℚ_[p] → ℚ_[p]) (e : Fin n → MvPolynomial σ ℚ_[p])
    (s : ℕ → ℚ_[p]) (c : Fin n → Fin n → ℕ → ℚ_[p]),
    LinearIndependent ℤ_[p] e →
    (∀ j (a : ℚ_[p]) u v, Ψ j (a • u) v = a * Ψ j u v) → (∀ j u u' v, Ψ j (u + u') v = Ψ j u v + Ψ j u' v) →
    (∀ j (a : ℚ_[p]) u v, Ψ j u (a • v) = a * Ψ j u v) → (∀ j u v v', Ψ j u (v + v') = Ψ j u v + Ψ j u v') →
    0 < Y0 → Y0 ≤ p ^ h → del + 1 ≤ p ^ h → 0 ≤ k → (∀ a b i, ‖c a b i‖ ≤ 1) →
    (Formalism.GM.binMatK ℚ_[p] del c).det ≠ 0 →
    -Real.logb p ‖(Formalism.GM.binMatK ℚ_[p] del c).det.leadingCoeff‖ +
        ((Formalism.GM.binMatK ℚ_[p] del c).det.natDegree : ℝ) / ((p : ℝ) - 1) ≤ (n : ℝ) * La0 →
    (∀ j ∈ Finset.range Y0, s j ≠ 0 ∧ ‖s j‖ ≤ 1 ∧ ∀ a b,
      s j * Ψ j (e a) (e b) =
        ((Formalism.GM.binMatK ℚ_[p] del c).map (Polynomial.eval (((t0 + j : ℕ) : ℚ_[p])))) a b) →
    (∑ j ∈ Finset.range Y0, (Formalism.GM.M.bad p (Ψ j) (Submodule.span ℤ_[p] (Set.range e)) k : ℝ)) ≤
      (Y0 : ℝ) * ((n : ℝ) * ((del : ℝ) / Y0 + (La0 + (del : ℝ) * h / Y0) / ((k : ℝ) + 1)))
end Formalism.MainNotions.G.GramWindowAlt
end


