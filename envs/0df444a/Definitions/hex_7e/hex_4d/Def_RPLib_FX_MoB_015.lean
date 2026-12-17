-- Prove2me | Definitions.hex_7e.hex_4d.Def_RPLib_FX_MoB_015
-- name    : RPLib_FX_MoB_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:22:32.894717+00:00
-- url     : https://prove2.me/theorems/7e4d568c-10c0-5312-b209-4db7ffac9fc0
-- title:
--   Katz's fourth-moment reduction, library file 015
-- statement:
--   File 015 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArtinVan_Rng`: S4-EtArtinVan, part 1: the vanishing-range form of Leray
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_a1.hex_20.Def_RPLib_FX_MoB_012

/-!
# Katz's fourth-moment bound, library file 015

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArtinVan_Rng`: S4-EtArtinVan, part 1: the vanishing-range form of Leray
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArtinVan_Rng =====
section

/-!
# S4-EtArtinVan, part 1: the vanishing-range form of Leray

`adj : L ⊣ R` with `L` exact, `C` with enough injectives.
* **`ext_eq_zero_of_range`**: if `R^q N = 0` for all `q > a` and `Ext^p(A, M) = 0` for every `M` and
  every `p > b`, then `Ext^n(L A, N) = 0` for every `n > a + b`
  (induction on `a` by the dimension shift `N ↪ P⁰ ↠ Qc P` of S4-EtLeray).
* **`H_eq_zero_of_range`** (étale sheaves, `h : X ⟶ Y`): `R^q h_* N = 0` for `q > a` and
  cohomological dimension `≤ b` on `Y` give `H^n(X, N) = 0` for `n > a + b`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtArtinVan

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe w v v' u u'

section Generic

end Generic

variable {Λ : Type u} [CommRing Λ]

/-- **Vanishing-range Leray for `h_*`**: if `R^q h_* N = 0` for `q > a` and every sheaf on `Y` has
`H^p = 0` for `p > b`, then `H^n(X, N) = 0` for `n > a + b`. -/
theorem H_eq_zero_of_range {X Y : Scheme.{u}} (h : X ⟶ Y) (b : ℕ)
    (hb : ∀ (M : EtSh Λ Y) (p : ℕ), b < p → ∀ e : H Λ M p, e = 0) (a : ℕ) (N : EtSh Λ X)
    (hN : ∀ q : ℕ, a < q → IsZero (((push h Λ).rightDerived q).obj N)) (n : ℕ) (hn : a + b < n)
    (e : H Λ N n) : e = 0 := by
  obtain ⟨x, rfl⟩ := (extIsoLeft (EtMV.pullUnit Λ h) N n).surjective e
  rw [ext_eq_zero_of_range (pullAdj h Λ) (unitSh Λ Y) b hb a N hN n hn x, map_zero]

end RamanujanPetersson.EtArtinVan

end

end


