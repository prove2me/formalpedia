-- Prove2me | Definitions.hex_0d.hex_fa.Def_RPLib_FX_MoA_012
-- name    : RPLib_FX_MoA_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:54:45.418866+00:00
-- url     : https://prove2.me/theorems/0dfa1194-9891-5265-a33e-e4d4a8a7e648
-- title:
--   Katz's fourth-moment reduction, library file 012
-- statement:
--   File 012 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
--   * `S4.Def_RP_FourierA_P8Ab2`: S4-FourierA, part 7b: **P8 absolute on `A^2`**: `H^*_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` for `(c1, c2) ≠ 0`
--   * `S4.Def_RP_FourierA_P8Stk2`: S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`
--   * `S4.Def_RP_MomentA_Orth`: S4-MomentA, file 23: the second Leray and Fourier orthogonality on the top floor
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_4b.hex_24.Def_RPLib_FX_MoA_002
import Definitions.hex_49.hex_85.Def_RPLib_FX_MoA_003
import Definitions.hex_34.hex_72.Def_RPLib_FX_MoA_004
import Definitions.hex_80.hex_7d.Def_RPLib_FX_MoA_005
import Definitions.hex_07.hex_90.Def_RPLib_FX_MoA_006
import Definitions.hex_da.hex_9b.Def_RPLib_FX_MoA_007
import Definitions.hex_66.hex_eb.Def_RPLib_FX_MoA_008
import Definitions.hex_f5.hex_de.Def_RPLib_FX_MoA_009

/-!
# Katz's fourth-moment reduction, library file 012

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
* `S4.Def_RP_FourierA_P8Ab2`: S4-FourierA, part 7b: **P8 absolute on `A^2`**: `H^*_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` for `(c1, c2) ≠ 0`
* `S4.Def_RP_FourierA_P8Stk2`: S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`
* `S4.Def_RP_MomentA_Orth`: S4-MomentA, file 23: the second Leray and Fourier orthogonality on the top floor
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FourierA_P8Ab1 =====
section

/-!
# S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`

`A^1 = An K 1`, `A^2 = An K 2 = A^1 ×_K A^1` (S4-EtCompact `An`), coordinates `T1` (base) and `T2` (fibre of
`An.proj K 1`), constants `c_j ∈ Γ(Spec K, ⊤)`.
* `h_eq_zero_of_isZero`, `subsingleton_hc_of_isZero`: cohomology of a zero sheaf vanishes;
* `isZero_rshriek_lpsiLin_unit`: `R^q pr_! L_psi(g + t·h) = 0` for every `q` when `h` is a unit;
* `hc_an_lt`: low degrees of the one-row Leray for `A^(n+1) ⟶ A^n`;
* `kerA1 c = L_psi(c·T)` on `A^1`, **`subsingleton_hc_an1`**: `H^k_c(A^1, L_psi(c·T)) = 0` for `c ≠ 0`;
* `kerA2 c1 c2 = L_psi(c1·T1 + c2·T2)` on `A^2` (used in part 7b).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C3

section Zero

end Zero

section Unit

end Unit

section An

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

variable (hψ : ∃ a, IsUnit (ψ a - 1))

include p l hl m hΛ hψ in
/-- **P8 absolute, `A^1`**: `H^k_c(A^1, L_psi(c·T)) = 0` for `c ≠ 0`. -/
theorem subsingleton_hc_an1 (c : Γ(Spec (CommRingCat.of K), ⊤)) (hc : c ≠ 0) (k : ℕ) :
    Subsingleton ((An.cpt K 1).Hc Λ Set.univ (kerA1 Fq K Λ ψ c) k) := by
  have hz : ∀ q, IsZero (((An.projCpt K 0).Rshriek Λ q).obj (kerA1 Fq K Λ ψ c)) := fun q =>
    isZero_rshriek_lpsiLin_unit K Λ p l hl m hΛ (An.toSpecK K 0) Fq ψ hψ 0 c (isUnit_of_ne_zero_specK c hc) q
  have := subsingleton_hc_of_isZero (An.cpt K 0) (hz 0) k
  exact (anLerayEquiv K Λ p l hl m hΛ 0 _ 0 (fun q _ => hz q) k).symm.injective.subsingleton

end An

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_P8Ab2 =====
section

/-!
# S4-FourierA, part 7b: **P8 absolute on `A^2`**: `H^*_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` for `(c1, c2) ≠ 0`

* **`subsingleton_hc_an2`**: `H^k_c(A^2, L_psi(c1·T1 + c2·T2)) = 0` for `(c1, c2) ≠ 0` (one-row Leray along
  `A^2 ⟶ A^1` with P8 `n = 1` and `r2LpsiLift`);
* `subsingleton_hc_an2_zero`: `H^k_c(A^2, L_psi(0)) = 0` for `k ≠ 4`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C3

section An

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

variable (hψ : ∃ a, IsUnit (ψ a - 1))

include p l hl m hΛ hψ in
/-- **P8 absolute, `A^2`**: `H^k_c(A^2, L_psi(c1·T1 + c2·T2)) = 0` for `(c1, c2) ≠ 0`. -/
theorem subsingleton_hc_an2 (c1 c2 : Γ(Spec (CommRingCat.of K), ⊤)) (hc : c1 ≠ 0 ∨ c2 ≠ 0) (k : ℕ) :
    Subsingleton ((An.cpt K 2).Hc Λ Set.univ (kerA2 Fq K Λ ψ c1 c2) k) := by
  have hF : ∀ q : ℕ, q ≠ 2 → IsZero (((An.projCpt K 1).Rshriek Λ q).obj (kerA2 Fq K Λ ψ c1 c2)) :=
    fun q hq => p8_isZero_one Fq K Λ ψ p l hl m hΛ (An.toSpecK K 1) _ _ q hq
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact ⟨fun a b => (hc_an_lt K Λ p l hl m hΛ 1 _ 2 hF k hk a).trans
      (hc_an_lt K Λ p l hl m hΛ 1 _ 2 hF k hk b).symm⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hsub : Subsingleton ((An.cpt K 1).Hc Λ Set.univ
      (((An.projCpt K 1).Rshriek Λ 2).obj (kerA2 Fq K Λ ψ c1 c2)) j) := by
    by_cases hc2 : c2 = 0
    · have hc1 : c1 ≠ 0 := hc.resolve_right (not_not.2 hc2)
      subst hc2
      have e : ((An.projCpt K 1).Rshriek Λ 2).obj (kerA2 Fq K Λ ψ c1 0) ≅ kerA1 Fq K Λ ψ c1 :=
        ((A1.cptOver K (An.toSpecK K 1)).Rshriek Λ 2).mapIso (lpsiCongr Fq Λ ψ rfl (by rw [map_zero])) ≪≫
          r2LpsiLift Fq K Λ ψ p l hl m hΛ (An.toSpecK K 1) (linP K (An.toSpecK K 0) 0 c1) ≪≫
          lpsiCongr Fq Λ ψ rfl rfl
      have := subsingleton_hc_an1 Fq K Λ ψ p l hl m hΛ hψ c1 hc1 j
      exact (hcIso Λ (An.cpt K 1) e j).injective.subsingleton
    · exact subsingleton_hc_of_isZero (An.cpt K 1)
        (isZero_rshriek_lpsiLin_unit K Λ p l hl m hΛ (An.toSpecK K 1) Fq ψ hψ _ _
          ((isUnit_of_ne_zero_specK c2 hc2).map _) 2) j
  exact (anLerayEquiv K Λ p l hl m hΛ 1 _ 2 hF j).symm.injective.subsingleton

end An

end RamanujanPetersson.FourierA

end

end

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

include p l hl m hΛ in
/-- Stalk vanishing of `R^q c_! F` on `A^2_S ⟶ S` from the fibre at a `K`-rational geometric point. -/
theorem isZero_stalk_rshriek_an2_of_fib (s : GeomPt S) [IsIso (s.pt ≫ gS)]
    (F : EtSh Λ (pullback (An.toSpecK K 2) gS)) (q : ℕ)
    (h : Subsingleton ((An.cpt K 2).Hc Λ Set.univ ((pull (fibSec2 K gS s) Λ).obj F) q)) :
    IsZero ((s.stalkF Λ).obj ((((An.cpt K 2).baseChange gS).Rshriek Λ q).obj F)) := by
  obtain ⟨e⟩ := nonempty_stalkFibL ((An.cpt K 2).baseChange gS) s
    (IsTower.good K Λ p l hl m hΛ gS s (isTower_an2 K gS)) F q
  have h1 := subsingleton_fib2_of_sec K Λ gS s F q h
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

end Stalk

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_MomentA_Orth =====
section

/-!
# S4-MomentA, file 23: the second Leray and Fourier orthogonality on the top floor

**`orthIso`**: for the family `Fn j = famFn (P j) (Q j) (R j) T1A T2A` over `S = A²`,
`H^(m+4)_c(ovX 4, ovW 4) ≅ H^m_c(A⁴, iV_* iV^*(L_ψ(anSum P 4) ⊗ anExt 4))`, where
`iV : V ⟶ A⁴` is the closed subscheme `V(anSum Q 4, anSum R 4)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtOrth

section Orth

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (hψ : ∃ a, IsUnit (ψ a - 1)) (P Q R : ℕ → K[X])
  (M : ℕ → EtSh Λ (A1 K)) (hM : ∀ k : ℕ, FreeClosedStalks Λ (M k))

omit [IsNoetherianRing Λ] [Finite Λ] [Algebra.IsAlgebraic Fq K] in
include hM in
theorem freeClosed_coefW (k : ℕ) : FreeClosedStalks Λ (coefW Fq K Λ ψ P M k) :=
  freeClosed_tens _ _ (freeClosedStalks_Lpsi Fq Λ ψ _ _) (freeClosed_anExt K Λ M hM k)

end Orth

end RamanujanPetersson.MomentA

end

end


