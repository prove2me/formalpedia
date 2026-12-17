-- Prove2me | Definitions.hex_2d.hex_b6.Def_RPLib_FX_MoA_014
-- name    : RPLib_FX_MoA_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:51:56.895294+00:00
-- url     : https://prove2.me/theorems/2db63910-5517-5b1a-9ad9-b20bf02af0af
-- title:
--   Katz's fourth-moment reduction, library file 014
-- statement:
--   File 014 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Bcr`: S4-MomentA, file 4: base change of `R^q pr_!` of a family sheaf
--   * `S4.Def_RP_MomentA_Cha`: S4-MomentA, file 11: the two sheaf isomorphisms of a chain step
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_66.hex_eb.Def_RPLib_FX_MoA_008

/-!
# Katz's fourth-moment reduction, library file 014

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Bcr`: S4-MomentA, file 4: base change of `R^q pr_!` of a family sheaf
* `S4.Def_RP_MomentA_Cha`: S4-MomentA, file 11: the two sheaf isomorphisms of a chain step
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Bcr =====
section

/-!
# S4-MomentA, file 4: base change of `R^q pr_!` of a family sheaf

With `hg : g ≫ gS₀ = gS` (so `g : S ⟶ S₀` over `Spec K`):
* `bcM_eq`: `bcM` is `FourierA.bcMap`;
* **`bcFamRIso`**: `g^* R^q pr_!(L_ψ(Fn) ⊗ pr_T^*M) ≅ R^q pr_!(L_ψ(bcM^♯ Fn) ⊗ pr_T^*M)`;
* **`isZero_bcFam`**: the rows that vanish over `S₀` vanish over `S`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth

section Bcr

end Bcr

section BcrIso

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S₀ : Scheme.{0}} [IsNoetherian S] [IsNoetherian S₀]
  (gS₀ : S₀ ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS₀]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S ⟶ S₀) (hg : g ≫ gS₀ = gS)

include p l hl m hΛ in
/-- **Base change for `R^q pr_!` along `g : S ⟶ S₀`**. -/
def bcRIso (q : ℕ) (F : EtSh Λ (pullback (A1.toSpecK K) gS₀)) :
    (pull g Λ).obj (((A1.cptOver K gS₀).Rshriek Λ q).obj F) ≅
      ((A1.cptOver K gS).Rshriek Λ q).obj ((pull (bcM K gS₀ gS g hg) Λ).obj F) := by
  subst hg
  exact FourierA.bcA1Iso K Λ p l hl m hΛ gS₀ g q F ≪≫
    ((A1.cptOver K (g ≫ gS₀)).Rshriek Λ q).mapIso
      (((pullCongr Λ (bcM_eq K gS₀ g)).app F).symm)

end BcrIso

section Fam

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S₀ : Scheme.{0}} [IsNoetherian S]
  [IsNoetherian S₀] (gS₀ : S₀ ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS₀]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S ⟶ S₀) (hg : g ≫ gS₀ = gS)

include p l hl m hΛ in
/-- **Base change of the rows of a family sheaf**. -/
def bcFamRIso (q : ℕ) (Fn : Γ(pullback (A1.toSpecK K) gS₀, ⊤)) (M : EtSh Λ (A1 K)) :
    (pull g Λ).obj (((A1.cptOver K gS₀).Rshriek Λ q).obj (famSh Fq K Λ ψ gS₀ Fn M)) ≅
      ((A1.cptOver K gS).Rshriek Λ q).obj
        (famSh Fq K Λ ψ gS ((bcM K gS₀ gS g hg).appTop.hom Fn) M) :=
  bcRIso K Λ p l hl m hΛ gS₀ gS g hg q _ ≪≫
    ((A1.cptOver K gS).Rshriek Λ q).mapIso (bcFamIso Fq K Λ ψ gS₀ gS g hg Fn M)

end Fam

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Cha =====
section

/-!
# S4-MomentA, file 11: the two sheaf isomorphisms of a chain step

Over `g : S ⟶ S₀`, with `G = R^1 pr_!(L_ψ(Fn) ⊗ pr_T^*M)` on `S₀`:
* **`chnL`**: `g^*(G ⊗ H) ⊗ W ≅ R^1 pr_!(L_ψ(bcM^♯ Fn) ⊗ pr_T^*M) ⊗ (g^*H ⊗ W)`;
* **`chnR`**: `Φ ⊗ pr^*(g^*H ⊗ W) ≅ (pr ≫ g)^*H ⊗ (Φ ⊗ pr^*W)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4

section Fam

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S₀ : Scheme.{0}} [IsNoetherian S]
  [IsNoetherian S₀] (gS₀ : S₀ ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS₀]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S ⟶ S₀) (hg : g ≫ gS₀ = gS)

include p l hl m hΛ in
/-- The left-hand regrouping, with base change of `R^1 pr_!`. -/
def chnL (Fn : Γ(pullback (A1.toSpecK K) gS₀, ⊤)) (M : EtSh Λ (A1 K)) (H : EtSh Λ S₀)
    (W : EtSh Λ S) :
    (pull g Λ).obj (((A1.cptOver K gS₀).Rshriek Λ 1).obj (famSh Fq K Λ ψ gS₀ Fn M) ⊗ H) ⊗ W ≅
      ((A1.cptOver K gS).Rshriek Λ 1).obj
        (famSh Fq K Λ ψ gS ((bcM K gS₀ gS g hg).appTop.hom Fn) M) ⊗ ((pull g Λ).obj H ⊗ W) :=
  whiskerRightIso (pullTensIsoGen Λ g _ H) W ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso (bcFamRIso Fq K Λ ψ p l hl m hΛ gS₀ gS g hg 1 Fn M) _

end Fam

end RamanujanPetersson.MomentA

end

end


