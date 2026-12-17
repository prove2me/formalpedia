-- Prove2me | Definitions.hex_09.hex_c1.Def_RPLib_FX_MoA_020
-- name    : RPLib_FX_MoA_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T05:31:36.129539+00:00
-- url     : https://prove2.me/theorems/09c1a522-1c1d-522b-97d2-f889dee8f08e
-- title:
--   Katz's fourth-moment reduction, library file 020
-- statement:
--   File 020 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierA_P8Res2`: S4-FourierA, part 10c: `R^4 pr_! L_psi(a1·T1 + a2·T2)` restricted to `V(a1, a2)`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_b8.hex_73.Def_RPLib_FX_MoA_011
import Definitions.hex_f6.hex_e9.Def_RPLib_FX_MoA_013

/-!
# Katz's fourth-moment reduction, library file 020

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FourierA_P8Res2`: S4-FourierA, part 10c: `R^4 pr_! L_psi(a1·T1 + a2·T2)` restricted to `V(a1, a2)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierA_P8Res2 =====
section

/-!
# S4-FourierA, part 10c: `R^4 pr_! L_psi(a1·T1 + a2·T2)` restricted to `V(a1, a2)`

* `bcAn2LpsiIso`: `g^* R^q c_! L_psi(a1·T1 + a2·T2) ≅ R^q c'_! L_psi(g^*a1·T1 + g^*a2·T2)`;
* `lin2_zero_zero`, `r4Unit`: `R^4 c_! Λ ≅ Λ_S` on `A^2_S ⟶ S` (S4-EtPBC-C3 `An.rTr` with the twist trivialized);
* **`p8ResTwo`**: for `g : S' ⟶ S` with `g^* a1 = g^* a2 = 0`, `g^* R^4 c_! L_psi(a1·T1 + a2·T2) ≅ Λ_S'`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- `R^4 c_! Λ ≅ Λ_S` for `c : A^2_S ⟶ S`. -/
def r4Unit {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] :
    (((An.cpt K 2).baseChange gS).Rshriek Λ 4).obj (unitSh Λ (pullback (An.toSpecK K 2) gS)) ≅
      unitSh Λ S :=
  (((An.cpt K 2).baseChange gS).Rshriek Λ 4).mapIso (twTrivL K Λ l hl m hΛ _ _).symm ≪≫
    An.rTr K Λ p l hl m hΛ gS 1

variable {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S' ⟶ S) [LocallyOfFiniteType (g ≫ gS)]
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] (ψ : AddChar Fq Λ)

/-- `bcAn2Iso` for `L_psi(a1·T1 + a2·T2)`. -/
def bcAn2LpsiIso (q : ℕ) (a1 a2 : Γ(S, ⊤)) :
    (pull g Λ).obj ((((An.cpt K 2).baseChange gS).Rshriek Λ q).obj
        (Lpsi Fq Λ ψ _ (ι2 K gS Fq) (lin2 K gS a1 a2))) ≅
      (((An.cpt K 2).baseChange (g ≫ gS)).Rshriek Λ q).obj
        (Lpsi Fq Λ ψ _ (ι2 K (g ≫ gS) Fq) (lin2 K (g ≫ gS) (g.appTop.hom a1) (g.appTop.hom a2))) :=
  bcAn2Iso K Λ p l hl m hΛ gS g q _ ≪≫ (((An.cpt K 2).baseChange (g ≫ gS)).Rshriek Λ q).mapIso
    (pullLpsiIso Fq Λ ψ (bcMap2 K gS g) _ _ ≪≫
      lpsiCongr Fq Λ ψ (bcMap2_ι2 K gS g Fq) (bcMap2_lin2 K gS g a1 a2))

end RamanujanPetersson.FourierA

end

end


