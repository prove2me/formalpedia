-- Prove2me | Definitions.hex_71.hex_a3.Def_SelectionBiasReg_Regularity_v2
-- name    : SelectionBiasReg_Regularity_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T16:46:21.401897+00:00
-- url     : https://prove2.me/theorems/71a36eee-9c43-583c-9cc6-b4200a2dacba
-- title:
--   Covering numbers with cover elements in the class, and the product $M(\gamma)$ of Theorem 4.3
-- statement:
--   1. **Covering number** (`coverNumIn`). For a class $H$ with a distance $d$ and $\gamma\ge0$, a $\gamma$-cover of $H$ is a finite subset $C\subseteq H$ such that every $h\in H$ has some $c\in C$ with $d(h,c)\le\gamma$. The covering number $N_{\gamma,d}(H)\in\mathbb N\cup\{\infty\}$ is the least size of a $\gamma$-cover ($\infty$ if there is none; $0$ exactly when $H=\emptyset$).
--   2. **The quantity $M(\gamma)$** (`coverProductIn`). For classes $F$ (regressors), $S$ (selection functions), $D$ (covariate laws), $Q$ (noise densities) and a reference law $\mu$ on $\mathcal X\times\mathbb R$ with first marginal $\mu_X$,
--   $$M(\gamma)=N_{\gamma,L^1(\mu_X)}(F)\cdot N_{\gamma,L^1(\mu)}(S)\cdot N_{\gamma,TV}(D)\cdot N_{\gamma,TV}(Q).$$
--
--   **Formalization Note.** These replace `coverNum` and `coverProduct` of `Def_SelectionBiasReg_Regularity`, which allow cover elements outside the class (arbitrary elements of the ambient type). The paper describes a cover as "a finite subset of a class" (p. 20), and the proof of Theorem B.1 uses that the cover elements belong to the classes (for example the translation-Lipschitz property of the covering densities). With arbitrary elements the total-variation covering numbers degenerate: `tvDist` is a real-valued supremum, which evaluates to $0$ against a measure that is not finite, so one such element covers every class. The distances `l1Dist`, `l1DistSel`, `tvDistE`, `tvDistQ` and all other objects are reused unchanged.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem 4.3 and the discussion after it, pp. 19–20; Definition 12, p. 51; Theorem B.1, pp. 52–55

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-! # Internal covering numbers and the quantity `M(γ)` built from them

Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Theorem 4.3 and the discussion after it
(pp. 19–20: "a ζ-cover is a finite subset of a class such that every element of the class is
within distance ζ of at least one element in the subset"), Definition 12 (p. 51), Theorem B.1
(pp. 52–55).

`coverNum` of `Def_SelectionBiasReg_Regularity` lets cover elements be arbitrary elements of the
ambient type. For the total-variation distances `tvDistE`, `tvDistQ` this admits centres that are
not probability measures, for which the real-valued supremum defining `tvDist` is unbounded and
evaluates to `0`; one such centre then covers every class. The paper's covers are finite subsets
of the class, and the proof of Theorem B.1 uses that the centres belong to the classes. -/

variable {X : Type*} [MeasurableSpace X]

/-- **Covering number with cover elements in the class** (p. 20; Definition 12, p. 51):
the least size of a finite set `C ⊆ H` such that every `h ∈ H` is within `d`-distance `γ` of some
element of `C`.

**Formalization Note.** Valued in `ℕ∞`: it is `⊤` when no finite cover exists, and `0` exactly
when `H` is empty. -/
noncomputable def coverNumIn {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) (H : Set α) : ℕ∞ :=
  ⨅ (C : Finset α) (_ : (↑C : Set α) ⊆ H)
    (_ : ∀ h ∈ H, ∃ c ∈ C, dist h c ≤ ENNReal.ofReal γ), (C.card : ℕ∞)

/-- The quantity `M(γ) = N_{γ,‖·‖_{L¹(μ_X)}}(F) · N_{γ,‖·‖_{L¹(μ)}}(S) · N_{γ,TV}(D) · N_{γ,TV}(Q)`
of Theorem 4.3 (p. 19), with covers taken inside the classes (`coverNumIn`). -/
noncomputable def coverProductIn (F : Set (X → ℝ)) (S : Set (X → ℝ → ℝ)) (D : Set (Measure X))
    (Q : Set (ℝ → ℝ)) (μ : Measure (X × ℝ)) (γ : ℝ) : ℕ∞ :=
  coverNumIn (l1Dist (μ.map Prod.fst)) γ F * coverNumIn (l1DistSel μ) γ S *
    coverNumIn tvDistE γ D * coverNumIn tvDistQ γ Q

end SelectionBiasReg


