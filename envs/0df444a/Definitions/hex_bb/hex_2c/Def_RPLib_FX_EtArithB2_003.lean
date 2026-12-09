-- Prove2me | Definitions.hex_bb.hex_2c.Def_RPLib_FX_EtArithB2_003
-- name    : RPLib_FX_EtArithB2_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:49:58.195614+00:00
-- url     : https://prove2.me/theorems/bb2c12c6-be7c-583a-8478-6afd4226cba7
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 003
-- statement:
--   File 003 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
--   * `S4.Def_RP_EtPBC_C1_PbcC`: S4-EtPBC-C1, part 20b: the named equivalence `pbcEquivC` for `R^q f_!`
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_9c.hex_47.Def_RPLib_FX_EtArithB2_001

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 003

Declarations of the formalization of restriction of scalars resSc along a ring map Λ' → Λ for étale
sheaves (compatibility with pull, push, j_!, i_* j_!, tensor products and Weil structures; the induced map
resH on Ext), the level map lvl : (R^q f_! K')_s → (R^q f_! K)_s along a reduction map K' → resSc K at a
geometric point (via proper base change), its surjectivity (lvl_surjective_of_stalk), its bijectivity after
Λ ⊗_Λ' - (lvl_tens_bijective) and its compatibility with the arithmetic Frobenius (lvl_arith), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
* `S4.Def_RP_EtPBC_C1_PbcC`: S4-EtPBC-C1, part 20b: the named equivalence `pbcEquivC` for `R^q f_!`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_P4W =====
section

/-!
# S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`

* `ext_chase` (the `Ext` chase of the pair form, `HasExt` instances implicit), `p4_chase` (the sheaf chase),
  `chain4`, `chain0`, `chainS` (pastings of function identities);
* `acgH`: a pre-checked high-priority `AddCommGroup (H Λ F n)` instance (the kernel checks the raw
  `Ext.instAddCommGroup` term once, here, instead of once per scheme variable in every declaration);
* `hiso_apply`; `Ewa e x = e x` (`H ≃+ H`), `Ewha` (`H →+ H`), `Ewia` (`M ≃+ H`) as plain functions;
* `HEqv F G n` (the type `H^n(F) ≃+ H^n(G)`), `transH` (composition), `transH_apply`, `reflH`, `reflH_apply`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Chase

universe w

variable {C : Type*} [Category C] [Abelian C] {C' : Type*} [Category C'] [Abelian C']
  (L : C ⥤ C') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- **The `Ext` chase of the pair form** (`HasExt` instances implicit). -/
theorem ext_chase {hC : HasExt.{w} C} {hC' : HasExt.{w} C'} {A M M₁ : C} {A' Y₁ Y₂ Y₃ N : C'} {q : ℕ}
    (u : A' ⟶ L.obj A) (x : Ext.{w} A M q) (κ : L.obj M ⟶ Y₁) (b : Y₁ ⟶ Y₂) (e' : Y₂ ⟶ Y₃)
    (e₁ : M ⟶ M₁) (t : L.obj M₁ ⟶ N) (v : N ⟶ Y₃)
    (h : κ ≫ b ≫ e' = L.map e₁ ≫ t ≫ v) :
    ((((Ext.mk₀ u).comp (x.mapExactFunctor L) (zero_add q)).comp (Ext.mk₀ κ) (add_zero q)).comp
        (Ext.mk₀ b) (add_zero q)).comp (Ext.mk₀ e') (add_zero q) =
      (((Ext.mk₀ u).comp ((x.comp (Ext.mk₀ e₁) (add_zero q)).mapExactFunctor L) (zero_add q)).comp
        (Ext.mk₀ t) (add_zero q)).comp (Ext.mk₀ v) (add_zero q) := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Category.assoc, h]

end Chase

section Cat

variable {D E : Type*} [Category D] [Category E]

/-- **The sheaf chase of the pair form** (pure category theory): the ext cube `h`, the naturality `hN` of the
base change at `s'`, and `pa' ≫ pa = 𝟙`. -/
theorem p4_chase (G : D ⥤ E) {A0 A1 A2 A3 A4 A5 : E} {Q0 Q1 Q2 Q3 : D}
    {pa : A0 ⟶ A1} {pa' : A1 ⟶ A0} {pb : A0 ⟶ A2} {m1 : A1 ⟶ A3} {m2 : A3 ⟶ G.obj Q0}
    {x1 : Q0 ⟶ Q1} {x2 : Q1 ⟶ Q2} {x3 : Q2 ⟶ Q3}
    {n1 : A2 ⟶ A4} {i1 : A4 ⟶ G.obj Q2} {n2 : A4 ⟶ A5} {i0 : A5 ⟶ G.obj Q3}
    (h : pa ≫ m1 ≫ m2 ≫ G.map x1 ≫ G.map x2 = pb ≫ n1 ≫ i1)
    (hN : n2 ≫ i0 = i1 ≫ G.map x3) (hp : pa' ≫ pa = 𝟙 A1) :
    pa' ≫ pb ≫ n1 ≫ n2 ≫ i0 = m1 ≫ m2 ≫ G.map x1 ≫ G.map x2 ≫ G.map x3 := by
  rw [hN, ← reassoc_of% h, ← Category.assoc pa' pa, hp, Category.id_comp]

end Cat

/-- Pasting of three function identities (used with `Ewa`/`Ewia`-wrapped isomorphisms as the functions). -/
theorem chain4 {α β γ δ ε : Sort _} {P' : β → γ} {T : α → β} {F : δ → γ} {P : α → δ} {X : α → ε} {L : ε → γ}
    {E : ε → δ} (h1 : ∀ y, P' (T y) = L (X y)) (h2 : ∀ x, L x = F (E x)) (h3 : ∀ y, P y = E (X y)) (y : α) :
    P' (T y) = F (P y) := by
  rw [h1, h2, h3]

universe v₁ v₂ v₃ v₄ v₅ v₆

/-- Pasting for the identity step: `P (A y) = F (P y)` when `A` and `F` act as identities. -/
theorem chain0 {α : Sort v₁} {β : Sort v₂} {P : α → β} {A : α → α} {F : β → β} (hF : ∀ x, F x = x)
    (hA : ∀ y, A y = y) (y : α) : P (A y) = F (P y) := by
  rw [hA, hF]

/-- Pasting for one transport step: from `A = E ∘ O`, `Pa ∘ E = FE ∘ Po`, `Po ∘ O = FO ∘ Pb` and `Fa = FE ∘ FO`,
`Pa ∘ A = Fa ∘ Pb`. -/
theorem chainS {α : Sort v₁} {β : Sort v₂} {γ : Sort v₃} {δ : Sort v₄} {ε : Sort v₅} {ζ : Sort v₆}
    {A : α → β} {E : γ → β} {O : α → γ} {Pa : β → ζ} {FE : ε → ζ} {Po : γ → ε} {FO : δ → ε} {Pb : α → δ}
    {Fa : δ → ζ} (h1 : ∀ z, Pa (E z) = FE (Po z)) (h2 : ∀ y, Po (O y) = FO (Pb y))
    (h3 : ∀ x, Fa x = FE (FO x)) (hA : ∀ y, A y = E (O y)) (y : α) : Pa (A y) = Fa (Pb y) := by
  rw [hA, h1, h2, h3]

variable {Λ : Type u} [CommRing Λ]

/-- `e x` for `e : H^n(F) ≃+ H^k(G)` as a plain function. -/
abbrev Ewa {X1 Y1 : Scheme.{u}} {F : EtSh Λ X1} {G : EtSh Λ Y1} {n k : ℕ} (e : H Λ F n ≃+ H Λ G k)
    (a : H Λ F n) : H Λ G k :=
  e a

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtPBC_C1_PbcC =====
section

/-!
# S4-EtPBC-C1, part 20b: the named equivalence `pbcEquivC` for `R^q f_!`

* `hiso_hmap`: `H^n(Z, -)` on a commutative square whose sides are isomorphisms;
* `extFib c s F : ι^* (ext F) ≅ ext_s (F|X_s)` (`itExtNat` at `g = s.pt`) and `extFib_natural`;
* **`pbcEquivC c s hg F q : (R^q f_! F)_s ≃+ H^q(P_s, ext_s (F|X_s))`** (`pbcEquiv` for `c.fbar` on `c.ext F`, then
  `extFib`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

set_option backward.isDefEq.respectTransparency false

section Shriek

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)


end Shriek

end RamanujanPetersson.EtPBC.C1

end

end


