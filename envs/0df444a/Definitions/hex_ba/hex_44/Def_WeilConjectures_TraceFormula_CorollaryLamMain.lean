-- Prove2me | Definitions.hex_ba.hex_44.Def_WeilConjectures_TraceFormula_CorollaryLamMain
-- name    : WeilConjectures_TraceFormula_CorollaryLamMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T18:11:11.698072+00:00
-- url     : https://prove2.me/theorems/ba443781-bc15-53e5-b10c-a045688b43f8
-- title:
--   Level models in a higher universe yield quasi-isomorphism models
-- statement:
--   Let $p$ and $\ell$ be primes. `LamUnivHyp` is the statement that, for every scheme $X$ with an endomorphism $g$, a compatible system of flat level models of the cohomology of the constant sheaves $\mathbb Z/\ell^{\nu+1}$ with terms in `Type 1` (`LamModelU`), together with the finiteness of $H^i(X,\mathbb Z/\ell)$ and its vanishing beyond some $N$, gives a quasi-isomorphism model by bounded complexes of finite free modules given by matrices.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.9-4.12: the complexes $K_n$ computing $H^\bullet(X,\mathbb Z/\ell^{n+1})$, perfect, with $K_n\otimes\mathbb Z/\ell^n\cong K_{n-1}$, realized by flat (Godement) complexes truncated above the cohomological dimension and then by bounded complexes of finite free modules, pp. 95-98 (PDF pp. 100-103). SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_e9.hex_9c.Def_WeilConjectures_TraceFormula_CorollaryLamModel
import Definitions.hex_96.hex_75.Def_WeilConjectures_TraceFormula_QuasiIsoModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Level models in a higher universe yield quasi-isomorphism models -/

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory AlgebraicGeometry WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Assembly

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Named (algebraic) hypothesis: change of universe.** A bounded flat model with terms in
`Type 1`, together with the finiteness of `Hⁱ(X, ℤ/ℓ)` and its vanishing beyond `N`, gives a
`QuasiIsoModel` (matrix complexes). -/
def LamUnivHyp : Prop :=
  ∀ (X : Scheme.{0}) (g : X ⟶ X) (N : ℕ), (∀ i, Finite (Hfin ℓ X 0 i)) →
    (∀ i, N < i → Subsingleton (Hfin ℓ X 0 i)) → LamModelU.{0, 1} ℓ X g →
      Nonempty (QuasiIsoModel ℓ X g N)

variable (p : ℕ) [Fact p.Prime]

end WeilConjectures.TraceFormula.Lam


