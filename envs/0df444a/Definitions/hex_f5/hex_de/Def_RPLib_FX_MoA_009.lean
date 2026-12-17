-- Prove2me | Definitions.hex_f5.hex_de.Def_RPLib_FX_MoA_009
-- name    : RPLib_FX_MoA_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:22:31.214978+00:00
-- url     : https://prove2.me/theorems/f5dee3f3-f786-54b4-9ed8-f7eb72705f8b
-- title:
--   Katz's fourth-moment reduction, library file 009
-- statement:
--   File 009 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Inst`: S4-MomentA, file 3: named module instances on `H^n_c`
--   * `S4.Def_RP_MomentA_Mod`: S4-MomentA, file 10: `H^n_c` as bundled `Λ`-modules
--   * `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_RPLib_FX_FourB_001

/-!
# Katz's fourth-moment reduction, library file 009

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Inst`: S4-MomentA, file 3: named module instances on `H^n_c`
* `S4.Def_RP_MomentA_Mod`: S4-MomentA, file 10: `H^n_c` as bundled `Λ`-modules
* `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Inst =====
section

/-!
# S4-MomentA, file 3: named module instances on `H^n_c`

`H^n_c(c, F)` is an `abbrev`, so every statement about it carries a freshly synthesised
`AddCommGroup` / `Module` structure, and the kernel re-checks that structure once per occurrence
(measured: a single `LinearEquiv.trans` of two such statements costs ~64 s of kernel time, ~28 s
with the named instances below).  Declaring the two instances once as constants keeps every later
statement cheap.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

section Inst

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (T : Set X)
  (F : EtSh Λ X) (n : ℕ)

/-- The `AddCommGroup` structure on `H^n_c(c, F)` as a named constant. -/
instance hcAddCommGroup : AddCommGroup (c.Hc Λ T F n) := inferInstance

/-- The `Module Λ` structure on `H^n_c(c, F)` as a named constant. -/
instance hcModule : Module Λ (c.Hc Λ T F n) := inferInstance

end Inst

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Mod =====
section

/-!
# S4-MomentA, file 10: `H^n_c` as bundled `Λ`-modules

`LinearEquiv.trans` of two `H^n_c` statements costs ~28 s of kernel time (module structures are
re-checked at each occurrence).  As isomorphisms of the bundled objects `hcMod c F n`, compositions
are free:
* **`hcMod`**, **`hcModIso`** (functorial in the sheaf), `hcModEquiv` (back to `≃ₗ`);
* (`stepM`, one Leray step in this form, is in `Def_RP_MomentA_Stm`.)
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

section Mod

variable {Λ : Type} [CommRing Λ] {X B X' B' : Scheme.{0}} {f : X ⟶ B} {f' : X' ⟶ B'}

/-- **`H^n_c(c, F)` as an object of `Mod_Λ`**. -/
def hcMod (c : Cpt f) (F : EtSh Λ X) (n : ℕ) := ModuleCat.of Λ (c.Hc Λ Set.univ F n)

/-- A `Λ`-linear equivalence of `H^n_c`'s as an isomorphism of bundled modules. -/
def hcModOf {c : Cpt f} {c' : Cpt f'} {F : EtSh Λ X} {F' : EtSh Λ X'} {n n' : ℕ}
    (e : c.Hc Λ Set.univ F n ≃ₗ[Λ] c'.Hc Λ Set.univ F' n') : hcMod c F n ≅ hcMod c' F' n' :=
  e.toModuleIso

/-- **`hcMod` is functorial in the sheaf** (isomorphisms). -/
def hcModIso (c : Cpt f) {F G : EtSh Λ X} (e : F ≅ G) (n : ℕ) : hcMod c F n ≅ hcMod c G n :=
  hcModOf (Lisse2D.hcIsoL Λ c e n)

end Mod

end RamanujanPetersson.MomentA

end

end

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

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (ψ : AddChar Fq Λ)

include p l hl m hΛ in
/-- `R^q pr_! L_psi(g + t·h) = 0` for every `q` when `h` is a unit. -/
theorem isZero_rshriek_lpsiLin_unit (hψ : ∃ a, IsUnit (ψ a - 1)) (g h : Γ(S, ⊤)) (hh : IsUnit h) (q : ℕ) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g h))) :=
  isZero_of_closed gS _ fun x hx => by
    show IsZero (stalk Λ _ x)
    exact isZero_stalk_lpsiLin_off K Λ p l hl m hΛ gS Fq ψ hψ g h x hx
      (by simp [S.basicOpen_of_isUnit hh]) q

end Unit

section An

end An

end RamanujanPetersson.FourierA

end

end


