-- Prove2me | Definitions.hex_cc.hex_4d.Def_RPLib_FX_MoA_021
-- name    : RPLib_FX_MoA_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T05:26:15.673876+00:00
-- url     : https://prove2.me/theorems/cc4dfd24-68f3-5185-a1c2-4cb6a4ebf6d5
-- title:
--   Katz's fourth-moment reduction, library file 021
-- statement:
--   File 021 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierA_P8Stk2`: S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`
--   * `S4.Def_RP_MomentA_Orw`: S4-MomentA, file 21: the `R^4` row of the second Leray (Fourier orthogonality with coefficients)
--   * `S4.Def_RP_MomentA_Olz`: S4-MomentA, file 22a: inputs of the second Leray `A² × A⁴ ⟶ A⁴`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_0d.hex_fa.Def_RPLib_FX_MoA_012
import Definitions.hex_37.hex_73.Def_RPLib_FX_MoA_016

/-!
# Katz's fourth-moment reduction, library file 021

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FourierA_P8Stk2`: S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`
* `S4.Def_RP_MomentA_Orw`: S4-MomentA, file 21: the `R^4` row of the second Leray (Fourier orthogonality with coefficients)
* `S4.Def_RP_MomentA_Olz`: S4-MomentA, file 22a: inputs of the second Leray `A² × A⁴ ⟶ A⁴`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierA_P8Stk2 =====
section

/-!
# S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`

`c = (An.cpt K 2).baseChange gS`, the compactification of `A^2_S = A^2_K ×_K S ⟶ S`.
* `isTower_an2`: `c.fbar` is a tower over `K`;
* `subsingleton_fib2_of_sec`, `isZero_stalk_rshriek_an2_of_fib`: the stalk of `R^q c_! F` at a `K`-rational geometric
  point `s` vanishes when `H^q_c(A^2_K, fibSec2^* F) = 0` (the `n = 2` form of S4-EtOrth `subsingleton_fib_of_sec`);
* `subsingleton_hc_kerA2`: `H^q_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` if `q ≠ 4` or `(c1, c2) ≠ 0`;
* **`isZero_stalk_lin2`**: the stalk of `R^q c_! L_psi(a1·T1 + a2·T2)` at a closed `x` is `0` when `q ≠ 4` or
  `x ∈ D(a1) ∪ D(a2)`;
* **`p8_isZero_two`**: `R^q c_! L_psi(a1·T1 + a2·T2) = 0` for `q ≠ 4`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

section Stalk

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

variable (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] (ψ : AddChar Fq Λ)
  (hψ : ∃ a, IsUnit (ψ a - 1))

include p l hl m hΛ hψ in
/-- `H^q_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` if `q ≠ 4` or `(c1, c2) ≠ 0`. -/
theorem subsingleton_hc_kerA2 (c1 c2 : Γ(Spec (CommRingCat.of K), ⊤)) (q : ℕ) (h : q ≠ 4 ∨ c1 ≠ 0 ∨ c2 ≠ 0) :
    Subsingleton ((An.cpt K 2).Hc Λ Set.univ (kerA2 Fq K Λ ψ c1 c2) q) := by
  by_cases h0 : c1 ≠ 0 ∨ c2 ≠ 0
  · exact subsingleton_hc_an2 Fq K Λ ψ p l hl m hΛ hψ c1 c2 h0 q
  · obtain ⟨rfl, rfl⟩ : c1 = 0 ∧ c2 = 0 := by tauto
    exact subsingleton_hc_an2_zero Fq K Λ ψ p l hl m hΛ q (by tauto)

include p l hl m hΛ hψ in
/-- **Stalks off `V(a1, a2)` and outside degree 4**: the stalk of `R^q c_! L_psi(a1·T1 + a2·T2)` at a closed `x`
is `0` when `q ≠ 4` or `x ∈ D(a1) ∪ D(a2)`. -/
theorem isZero_stalk_lin2 (a1 a2 : Γ(S, ⊤)) (x : S) (hx : IsClosed ({x} : Set S)) (q : ℕ)
    (h : q ≠ 4 ∨ x ∈ S.basicOpen a1 ∨ x ∈ S.basicOpen a2) :
    IsZero (((geomPtAt x).stalkF Λ).obj ((((An.cpt K 2).baseChange gS).Rshriek Λ q).obj
      (Lpsi Fq Λ ψ _ (ι2 K gS Fq) (lin2 K gS a1 a2)))) := by
  have := isIso_geomPtAt gS x hx
  refine isZero_stalk_rshriek_an2_of_fib K Λ p l hl m hΛ gS (geomPtAt x) _ q ?_
  have h' : q ≠ 4 ∨ valK K gS (geomPtAt x) a1 ≠ 0 ∨ valK K gS (geomPtAt x) a2 ≠ 0 := by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (valK_ne_zero K gS _ a1 (by rwa [center_geomPtAt])))
    · exact Or.inr (Or.inr (valK_ne_zero K gS _ a2 (by rwa [center_geomPtAt])))
  have := subsingleton_hc_kerA2 K Λ p l hl m hΛ Fq ψ hψ _ _ q h'
  exact (hcIso Λ (An.cpt K 2) (fibKer2Iso K gS (geomPtAt x) Fq Λ ψ a1 a2) q).injective.subsingleton

include p l hl m hΛ hψ in
/-- **P8, `n = 2`, vanishing**: `R^q c_! L_psi(a1·T1 + a2·T2) = 0` for `q ≠ 4`. -/
theorem p8_isZero_two (a1 a2 : Γ(S, ⊤)) (q : ℕ) (hq : q ≠ 4) :
    IsZero ((((An.cpt K 2).baseChange gS).Rshriek Λ q).obj (Lpsi Fq Λ ψ _ (ι2 K gS Fq) (lin2 K gS a1 a2))) :=
  isZero_of_closed gS _ fun x hx => by
    show IsZero (stalk Λ _ x)
    exact isZero_stalk_lin2 K Λ p l hl m hΛ gS Fq ψ hψ a1 a2 x hx q (Or.inl hq)

end Stalk

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_MomentA_Orw =====
section

/-!
# S4-MomentA, file 21: the `R^4` row of the second Leray (Fourier orthogonality with coefficients)

For `W` on `S` with free closed stalks and `c = A²_S ⟶ S`:
* **`rowZero`**: `R^q c_!(L_ψ(a1·T1 + a2·T2) ⊗ pr₂^*W) = 0` for `q ≠ 4`;
* **`rowIso`**: `R^4 c_!(L_ψ(a1·T1 + a2·T2) ⊗ pr₂^*W) ≅ iV_*(iV^*W)` (`V = V(a1, a2)`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4

section Row

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

variable (hψ : ∃ a, IsUnit (ψ a - 1)) (a1 a2 : Γ(S, ⊤))

include p l hl m hΛ hψ in
/-- **Vanishing outside degree 4.** -/
theorem rowZero (W : EtSh Λ S) (hW : FreeClosedStalks Λ W) (q : ℕ) (hq : q ≠ 4) :
    IsZero ((((An.cpt K 2).baseChange gS).Rshriek Λ q).obj
      (Lpsi Fq Λ ψ _ (ι2 K gS Fq) (lin2 K gS a1 a2) ⊗
        (pull (pullback.snd (An.toSpecK K 2) gS) Λ).obj W)) :=
  IsZero.of_iso ((tensorRight W).map_isZero
      (p8_isZero_two K Λ p l hl m hΛ gS Fq ψ hψ a1 a2 q hq))
    (rowProj K Λ p l hl m hΛ gS W hW q _).symm

end Row

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Olz =====
section

/-!
# S4-MomentA, file 22a: inputs of the second Leray `A² × A⁴ ⟶ A⁴`

`good_an24` (proper base change for `prZ (An.cpt K 2) (An.cpt K 4)`), `orthF a1 a2 W`
`= L_ψ(lin2 a1 a2) ⊗ pr₂^*W` and its vanishing `orthF_zero` outside degree 4.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4

section Ler

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (hψ : ∃ a, IsUnit (ψ a - 1))
  (a1 a2 : Γ(An K 4, ⊤))

include p l hl m hΛ hψ in
theorem orthF_zero (W : EtSh Λ (An K 4)) (hW : FreeClosedStalks Λ W) (q : ℕ) (hq : q ≠ 4) :
    IsZero ((((An.cpt K 2).baseChange (An.toSpecK K 4)).Rshriek Λ q).obj (orthF Fq K Λ ψ a1 a2 W)) :=
  rowZero Fq K Λ ψ p l hl m hΛ (An.toSpecK K 4) hψ a1 a2 W hW q hq

end Ler

end RamanujanPetersson.MomentA

end

end


