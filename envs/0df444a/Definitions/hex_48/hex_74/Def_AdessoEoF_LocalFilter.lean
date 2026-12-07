-- Prove2me | Definitions.hex_48.hex_74.Def_AdessoEoF_LocalFilter
-- name    : AdessoEoF_LocalFilter
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:56.661669+00:00
-- url     : https://prove2.me/theorems/48747b0d-26a1-5c06-938e-603e68e766cf
-- title:
--   Local filters $(I+sX)C(I+tY)^{\mathsf T}$, $\mathrm{Tr}\,h(CC^\dagger)$ and Schmidt truncations
-- statement:
--   For a coefficient operator $C$ and bounded operators $X$ on $A$, $Y$ on $B$:
--
--   1. $C_{s,t}=(I+sX)\,C\,(I+tY)^{\mathsf T}$, the transpose taken in $B$'s basis;
--   2. $\mathrm{Tr}\,h(KK^\dagger)=\sum_l h(\sigma_l^2)$, $h(z)=z\ln z$, over the singular values $\sigma_l$ of $K$;
--   3. the Schmidt truncation $C_n=\sum_{l<n}c_l\,u_lv_l^{\mathsf T}$ of a Schmidt decomposition $C=\sum_lc_l\,u_lv_l^{\mathsf T}$.
--
--   These are the objects of Lemma S6.
--
--   **Formalization Note** $\mathrm{Tr}\,h$ uses a Schmidt decomposition chosen by `Classical.choose` (independent of the choice). Bounded operators are continuous linear maps on $\ell^2$.
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Sec. S6, Lemma S6, p. 14

import Mathlib
import Definitions.hex_1f.hex_10.Def_AdessoEoF_Matrices

open scoped ComplexConjugate

namespace AdessoEoF

/-!
# Local filters and the entropy functional `Φ(s, t)`

G. Adesso, *Optimality of Gaussian Entanglement of Formation*, arXiv:2608.01909v3,
Sec. S6, Lemma S6, p. 14.

For a coefficient operator `C` (`C_{ik}`, `i` on `A`, `k` on `B`), bounded operators `X` on `A`
and `Y` on `B`, and real `s, t`:

* `opEntry X i j = ⟨i|X|j⟩` (matrix of a bounded operator on `ℓ²(ι)`).
* `filtered C X Y s t = (I + sX) C (I + tY)ᵀ`, the transpose taken in `B`'s basis (Eq. (S3)).
* `trH K = Tr h(K K†) = ∑ₗ h(σₗ²)`, `h(z) = z ln z`, over the singular values `σₗ` of a Schmidt
  decomposition of `K`.
* `truncC c u v n = ∑_{l<n} cₗ uₗ vₗᵀ`, the Schmidt truncation of `C = ∑ₗ cₗ uₗ vₗᵀ` keeping the
  first `n` Schmidt terms (the `n` largest when `c` is decreasing).

**Formalization Note.** `trH` is computed from a Schmidt decomposition chosen with
`Classical.choose` (the value is independent of the choice: the nonzero `σₗ` are the singular
values with multiplicity, and `h(0) = 0`); it is a real series, absolutely convergent under the
logarithmic-moment hypothesis of Lemma S6.
-/

variable {ιA ιB : Type*}

open Classical in
/-- `⟨i|X|j⟩` for a bounded operator `X` on `ℓ²(ι)`. -/
noncomputable def opEntry {ι : Type*} (X : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)
    (i j : ι) : ℂ :=
  (X (lp.single 2 j (1 : ℂ))) i

open Classical in
/-- `C_{s,t} = (I + sX) C (I + tY)ᵀ`. -/
noncomputable def filtered (C : ιA → ιB → ℂ)
    (X : lp (fun _ : ιA => ℂ) 2 →L[ℂ] lp (fun _ : ιA => ℂ) 2)
    (Y : lp (fun _ : ιB => ℂ) 2 →L[ℂ] lp (fun _ : ιB => ℂ) 2) (s t : ℝ) : ιA → ιB → ℂ :=
  fun i k => ∑' i', ∑' k',
    ((if i = i' then 1 else 0) + (s : ℂ) * opEntry X i i') * C i' k' *
      ((if k = k' then 1 else 0) + (t : ℂ) * opEntry Y k k')

open Classical in
/-- `Tr h(K K†) = ∑ₗ σₗ² ln σₗ²` over the Schmidt coefficients of `K`. -/
noncomputable def trH (K : ιA → ιB → ℂ) : ℝ :=
  if h : ∃ c : ℕ → ℝ, ∃ u : ℕ → ιA → ℂ, ∃ v : ℕ → ιB → ℂ, IsSchmidt K c u v then
    ∑' l, (h.choose l) ^ 2 * Real.log ((h.choose l) ^ 2)
  else 0

/-- The Schmidt truncation `∑_{l<n} cₗ uₗ vₗᵀ`. -/
noncomputable def truncC (c : ℕ → ℝ) (u : ℕ → ιA → ℂ) (v : ℕ → ιB → ℂ) (n : ℕ) :
    ιA → ιB → ℂ :=
  fun i k => ∑ l ∈ Finset.range n, (c l : ℂ) * u l i * v l k

end AdessoEoF


