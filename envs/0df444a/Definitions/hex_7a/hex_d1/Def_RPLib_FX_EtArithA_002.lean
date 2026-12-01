-- Prove2me | Definitions.hex_7a.hex_d1.Def_RPLib_FX_EtArithA_002
-- name    : RPLib_FX_EtArithA_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T20:09:14.824825+00:00
-- url     : https://prove2.me/theorems/7ad1704d-6bfd-5379-bef9-cfa1f449485d
-- title:
--   Weil sheaves and Frobenius on compactly supported étale cohomology, library file 002
-- statement:
--   File 002 of the library for Weil sheaves and Frobenius on étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
--   * `S4.Def_RP_EtArith_A_ArithT`: S4-EtArith-A, part 11a (row P15-FROB): transport on `H^n(P, c.ext G)`
--   * `S4.Def_RP_EtArith_A_PlSq`: S4-EtArith-A, part KEY-SIGMA (face C, open piece, conjugates): the cell `plsqN`
--   * `S4.Def_RP_EtArith_A_OkL`: S4-EtArith-A, part KEY-SIGMA (face C, step L in hom form)
--   * `S4.Def_RP_EtArith_A_PrSqT`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): `pullRDerSq` is a base change morphism
--   * `S4.Def_RP_EtArith_A_OkK`: S4-EtArith-A, part KEY-SIGMA (face C bridges): `cptTr` and `openKeyIso` in aligned HEq form
--   * `S4.Def_RP_EtArith_A_AsmG`: S4-EtArith-A, part KEY-SIGMA: generic pasting for the `keyIso` σ-square
--   * `S4.Def_RP_EtArith_A_KsSigA`: S4-EtArith-A, part KEY-SIGMA: helpers for the σ-square of `keyIso`
--   * `S4.Def_RP_EtArith_A_OkFC`: S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in `openKeyIso` / `cptTr` form
--   * `S4.Def_RP_EtArith_A_InF`: S4-EtArith-A, part KEY-SIGMA: the inner face of the `keyIso` σ-square, generic form
--   * `S4.Def_RP_EtArith_A_KsCon`: S4-EtArith-A, part KEY-SIGMA: the concrete σ-square of `keyIso` in `extTr` form
--   * `S4.Def_RP_EtArith_A_KnGen`: S4-EtArith-A, part P5d: generic naturality lemmas for `keyIso`
--   * `S4.Def_RP_EtArith_A_KnGen2`: S4-EtArith-A, part P5d: rewrite-free wrappers of the `keyIso` naturality shapes
--   * `S4.Def_RP_EtArith_A_KeyMI`: S4-EtArith-A, part P5e (step E3): the morphism identity behind `hcLerayEquiv_arithHc`
--   * `S4.Def_RP_EtArith_A_TrBcB`: S4-EtArith-A, part P5a(ii): dimension shift on cocycle classes
--   * `S4.Def_RP_EtArith_A_LerA`: S4-EtArith-A, part P5b(i): the one-row Leray isomorphism is natural in the source `A`
--   * `S4.Def_RP_EtArith_A_ArCore`: S4-EtArith-A, part P5e (step E4): the Frobenius core of `hcLerayEquiv_arithHc` (`Ext` form)
--   * `S4.Def_RP_EtArith_A_ArEw`: S4-EtArith-A, part P5-FROB (step E5c, kernel helper): `Ew` and `comm4`
--   * `S4.Def_RP_EtArith_A_ArHT`: S4-EtArith-A, part P5e (step E1a): `hcTr` against `trE`
--   * `S4.Def_RP_EtArith_A_ArHL`: S4-EtArith-A, part P5-FROB (step E5): the one-row compact Leray isomorphism commutes with Frobenius
--   * `S4.Def_RP_EtArith_A_ArHF`: S4-EtArith-A, part P5-FROB (step E5e): the geometric Frobenius form
--
--   **Formalization note.** One file of a library formalizing Weil sheaves and Frobenius on étale cohomology with compact supports: for a compactification $X \to Z \to P \to B$ of $f\colon X \to B$ with an automorphism $\sigma$ (`CptIso c c`), a Weil sheaf is a sheaf $G$ with $\varphi\colon \sigma^* G \cong G$ (`WeilSh`); the arithmetic Frobenius `arithHc` on $H^n_c(X, G) = \operatorname{Ext}^n(\Lambda_P, i_* j_! G)$ is pullback along $\sigma$ followed by $\varphi$, the geometric Frobenius is `frobHc := arithHc⁻¹`, and $R^q f_!$ of a Weil sheaf is a Weil sheaf (`rshriekW`). The main results: the one-row compact Leray isomorphism $H^m_c(Y, R^i f_! G) \cong H^{m+i}_c(X_0 \times_S Y, G)$ (`hcLerayEquiv`) commutes with `arithHc` (`hcLerayEquiv_arithHc`) and with `frobHc` (`hcLerayEquiv_frobHc`). It builds on the proper base change and compact Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1 (Weil sheaves); SGA 4, Exposé XVII, §5.1 (Rf_!, Leray spectral sequence with compact supports), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Rapport] (Frobenius on cohomology with compact supports); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I §8

import Mathlib
import Definitions.hex_e8.hex_cd.Def_RPLib_FX_EtLerayHcL_001

/-!
# Weil sheaves and Frobenius on compactly supported étale cohomology, library file 002

Declarations of the formalization of Weil sheaves (WeilSh), the arithmetic and geometric Frobenius
on H^n_c (arithHc, frobHc = arithHc⁻¹) and their compatibility with the one-row compact Leray
isomorphism H^m_c(Y, R^i f_! G) ≅ H^(m+i)_c(X_0 ×_S Y, G) (hcLerayEquiv_arithHc, hcLerayEquiv_frobHc),
re-hosted declaration by declaration from the library modules below, on top of the proper base change
and compact Leray libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtLerayHcL. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
* `S4.Def_RP_EtArith_A_ArithT`: S4-EtArith-A, part 11a (row P15-FROB): transport on `H^n(P, c.ext G)`
* `S4.Def_RP_EtArith_A_PlSq`: S4-EtArith-A, part KEY-SIGMA (face C, open piece, conjugates): the cell `plsqN`
* `S4.Def_RP_EtArith_A_OkL`: S4-EtArith-A, part KEY-SIGMA (face C, step L in hom form)
* `S4.Def_RP_EtArith_A_PrSqT`: S4-EtArith-A, part KEY-SIGMA (face C, step C-c): `pullRDerSq` is a base change morphism
* `S4.Def_RP_EtArith_A_OkK`: S4-EtArith-A, part KEY-SIGMA (face C bridges): `cptTr` and `openKeyIso` in aligned HEq form
* `S4.Def_RP_EtArith_A_AsmG`: S4-EtArith-A, part KEY-SIGMA: generic pasting for the `keyIso` σ-square
* `S4.Def_RP_EtArith_A_KsSigA`: S4-EtArith-A, part KEY-SIGMA: helpers for the σ-square of `keyIso`
* `S4.Def_RP_EtArith_A_OkFC`: S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in `openKeyIso` / `cptTr` form
* `S4.Def_RP_EtArith_A_InF`: S4-EtArith-A, part KEY-SIGMA: the inner face of the `keyIso` σ-square, generic form
* `S4.Def_RP_EtArith_A_KsCon`: S4-EtArith-A, part KEY-SIGMA: the concrete σ-square of `keyIso` in `extTr` form
* `S4.Def_RP_EtArith_A_KnGen`: S4-EtArith-A, part P5d: generic naturality lemmas for `keyIso`
* `S4.Def_RP_EtArith_A_KnGen2`: S4-EtArith-A, part P5d: rewrite-free wrappers of the `keyIso` naturality shapes
* `S4.Def_RP_EtArith_A_KeyMI`: S4-EtArith-A, part P5e (step E3): the morphism identity behind `hcLerayEquiv_arithHc`
* `S4.Def_RP_EtArith_A_TrBcB`: S4-EtArith-A, part P5a(ii): dimension shift on cocycle classes
* `S4.Def_RP_EtArith_A_LerA`: S4-EtArith-A, part P5b(i): the one-row Leray isomorphism is natural in the source `A`
* `S4.Def_RP_EtArith_A_ArCore`: S4-EtArith-A, part P5e (step E4): the Frobenius core of `hcLerayEquiv_arithHc` (`Ext` form)
* `S4.Def_RP_EtArith_A_ArEw`: S4-EtArith-A, part P5-FROB (step E5c, kernel helper): `Ew` and `comm4`
* `S4.Def_RP_EtArith_A_ArHT`: S4-EtArith-A, part P5e (step E1a): `hcTr` against `trE`
* `S4.Def_RP_EtArith_A_ArHL`: S4-EtArith-A, part P5-FROB (step E5): the one-row compact Leray isomorphism commutes with Frobenius
* `S4.Def_RP_EtArith_A_ArHF`: S4-EtArith-A, part P5-FROB (step E5e): the geometric Frobenius form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_B_TensAdd =====
section

/-!
# S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct

* `stalk_whiskerLeft` / `stalk_whiskerRight`: stalks of whiskerings (the stalk functor is monoidal);
* **instance `MonoidalPreadditive (EtSh Λ X)`** (checked on stalks, `hom_ext_stalk`);
* `tensBiprodIso G A B : G ⊗ (A ⊞ B) ≅ (G ⊗ A) ⊞ (G ⊗ B)`;
* `Hmap_Hmap`, `Hmap_id'`, `Hmap_add'`, `Hmap_zero'`, **`Hbiprod A B n : H^n(A ⊞ B) ≃+ H^n(A) × H^n(B)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Tens

end Tens

section Gen

end Gen

section Tens2

end Tens2

section HAdd

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

theorem Hmap_Hmap {A B C : EtSh Λ X} (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) (x : H Λ A n) :
    Hmap Λ g n (Hmap Λ f n x) = Hmap Λ (f ≫ g) n x := by
  rw [Hmap_apply, Hmap_apply, Hmap_apply, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]

end HAdd

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtArith_A_ArithT =====
section

/-!
# S4-EtArith-A, part 11a (row P15-FROB): transport on `H^n(P, c.ext G)`

* `WeilHom.invW`: the inverse of a Weil map that is an isomorphism;
* `trE d G n : H^n(P, c.ext G) ≃+ H^n(P, c.ext (σ^* G))` for a self-`CptIso` `d : CptIso c c` (S4-EtPBC-C2's
  transport, no cut). Naturality and `arithE`: part 11b (`ArithE`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section Gen

end Gen

section Arith

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- **Transport along `d`** on `H^n(P, c.ext G)`: `H^n(P, c.ext G) ≃+ H^n(P, c.ext (σ^* G))`. -/
def trE (G : EtSh Λ X) (n : ℕ) :
    H Λ ((c.ext Λ).obj G) n ≃+ H Λ ((c.ext Λ).obj ((pull d.eX.hom Λ).obj G)) n :=
  (extPullEquiv (hC := @H._proof_3 Λ _ c.P) (hC' := @H._proof_3 Λ _ c.P)
    (pull d.eP.hom Λ) (pullUnit Λ d.eP.hom).hom n
    (pull_ext_bijective (Λ := Λ) d.eP.hom (unitSh Λ c.P) ((c.ext Λ).obj G) n)).trans
  (Hiso Λ (extTrApp d Λ G) n)

end Arith

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PlSq =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, open piece, conjugates): the cell `plsqN`

For a square `w0 : p ≫ f = s ≫ g` (`f`, `s` étale) and `e : W ⟶ Q` étale with `e ≫ p = a`, `e ≫ s = b`,
**`plsqN`** is the composite `b_! a^* ⟶ b_! e^* p^* ⟶ (e ≫ s)_! e^* p^* ⟶ s_! e_! e^* p^* ⟶ s_! p^* ⟶ g^* f_!`
(the last arrow `lshCell (f, g, p, s)`), the shape of EtLeray's `pullLshSq`.
**`conj_plsqN`**: its conjugate is `bcCell (s, f, g, p)` followed by the unit of `e` and the comparison
isomorphisms (`conj_counit_gen` computes the conjugate of the counit piece).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

universe u

/-- The conjugate of a whiskered counit is the whiskered unit (generic). -/
theorem conj_counit_gen {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {Lp : A ⥤ B} {Rp : B ⥤ A} (adjP : Lp ⊣ Rp) {Le : B ⥤ C} {Re : C ⥤ B} (adjE : Le ⊣ Re)
    {Ke : C ⥤ B} (adjK : Ke ⊣ Le) {Ks : B ⥤ D} {Ls : D ⥤ B} (adjS : Ks ⊣ Ls) :
    conjugateEquiv (adjP.comp adjS) ((adjP.comp adjE).comp (adjK.comp adjS))
      (Functor.whiskerLeft Lp (Functor.whiskerRight adjK.counit Ks)) =
      Functor.whiskerLeft Ls (Functor.whiskerRight adjE.unit Rp) := by
  ext N
  simp only [conjugateEquiv_apply_app, Adjunction.comp_unit_app, Adjunction.comp_counit_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, Functor.comp_map, Functor.map_comp,
    Category.assoc, Functor.id_obj]
  have h1 : Rp.map (Re.map (Le.map (adjS.unit.app (Ke.obj (Le.obj (Lp.obj (Rp.obj (Ls.obj N)))))))) ≫
      Rp.map (Re.map (Le.map (Ls.map (Ks.map (adjK.counit.app (Lp.obj (Rp.obj (Ls.obj N)))))))) =
      Rp.map (Re.map (Le.map (adjK.counit.app (Lp.obj (Rp.obj (Ls.obj N)))))) ≫
      Rp.map (Re.map (Le.map (adjS.unit.app (Lp.obj (Rp.obj (Ls.obj N)))))) := by
    simp only [← Functor.map_comp]
    congr 3
    exact (adjS.unit.naturality _).symm
  have h2 : Rp.map (Re.map (adjK.unit.app (Le.obj (Lp.obj (Rp.obj (Ls.obj N)))))) ≫
      Rp.map (Re.map (Le.map (adjK.counit.app (Lp.obj (Rp.obj (Ls.obj N)))))) = 𝟙 _ := by
    simp only [← Functor.map_comp, Adjunction.right_triangle_components]
    simp
  have h3 : Rp.map (Re.map (Le.map (adjS.unit.app (Lp.obj (Rp.obj (Ls.obj N)))))) ≫
      Rp.map (Re.map (Le.map (Ls.map (Ks.map (adjP.counit.app (Ls.obj N)))))) =
      Rp.map (Re.map (Le.map (adjP.counit.app (Ls.obj N)))) ≫
      Rp.map (Re.map (Le.map (adjS.unit.app (Ls.obj N)))) := by
    simp only [← Functor.map_comp]
    congr 3
    exact (adjS.unit.naturality _).symm
  have h4 : Rp.map (Re.map (Le.map (adjS.unit.app (Ls.obj N)))) ≫
      Rp.map (Re.map (Le.map (Ls.map (adjS.counit.app N)))) = 𝟙 _ := by
    simp only [← Functor.map_comp, Adjunction.right_triangle_components]
    simp
  have h5 : Rp.map (adjE.unit.app (Lp.obj (Rp.obj (Ls.obj N)))) ≫
      Rp.map (Re.map (Le.map (adjP.counit.app (Ls.obj N)))) =
      Rp.map (adjP.counit.app (Ls.obj N)) ≫ Rp.map (adjE.unit.app (Ls.obj N)) := by
    simp only [← Functor.map_comp]
    congr 1
    exact (adjE.unit.naturality _).symm
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
  erw [Category.comp_id]
  rw [h5, Adjunction.right_triangle_components_assoc]

section PlSq

end PlSq

section PlSq2

end PlSq2

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkL =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step L in hom form)

`okLshFace`: the lsh face of `openKeyIso` with the `pullLshSq` / `pullIdIso` pieces in the direction used by
`openKeyIso_hom_eq`, and the σ-isos `T`, `TP` given by their inverses (`trJ_inv_eq`). From `okCellJ` by
inverting the square (`sq_inv_flip`, pure category theory).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray

universe u

/-- Inverting a commutative square of isomorphisms. -/
theorem sq_inv_flip {D : Type*} [Category D] {A B C E G G' : D} (ti : A ⟶ B) (th : B ⟶ A) (fl : B ⟶ C)
    (fh : C ⟶ B) (q : C ⟶ E) (g1 : A ⟶ G) (g1h : G ⟶ A) (g2 : G ⟶ G') (g2h : G' ⟶ G) (pi : G' ⟶ E)
    (ph : E ⟶ G') (ht : th ≫ ti = 𝟙 B) (hf : fh ≫ fl = 𝟙 C) (hg1 : g1 ≫ g1h = 𝟙 A) (hg2 : g2 ≫ g2h = 𝟙 G)
    (hp : pi ≫ ph = 𝟙 G') (h : ti ≫ fl ≫ q = g1 ≫ g2 ≫ pi) : fh ≫ th = q ≫ ph ≫ g2h ≫ g1h := by
  have e := congrArg (fun k => fh ≫ th ≫ k ≫ ph ≫ g2h ≫ g1h) h
  simp only [Category.assoc, reassoc_of% ht, reassoc_of% hf, reassoc_of% hp, reassoc_of% hg2, hg1,
    Category.comp_id] at e
  exact e.symm

section LshFaceHom

end LshFaceHom

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PrSqT =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step C-c): `pullRDerSq` is a base change morphism

**`pullRDerSq_hom_eq`**: for a pullback square `sq : IsPullback a b f g` (`g` étale), EtLeray's
`pullRDerSq sq q Y : g^* R^q f_* Y ≅ R^q b_* a^* Y` is the degree-`q` base change morphism
`bcMorSq (a, g, f, b)`. Route: `prsq_stepA` (restriction part = `bcMorSq (snd, g, f, fst)`), `rdp_eq`,
`bcMorGen_isoTail` (iso tail along `e = sq.flip.isoPullback.hom`), `bcMorGen_transport` with the cell
identity `prsq_cell` (sections, `ppsq_sec_gen`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section TailGen

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {C' : Type u₃} [Category.{v₃} C']
  {D' : Type u₄} [Category.{v₄} D'] {C'' : Type u₅} [Category.{v₅} C'']
  {R : C ⥤ D} {R' : C' ⥤ D'} {R'' : C'' ⥤ D'} {Lc : C ⥤ C'} {Ld : D ⥤ D'} {Lc' : C' ⥤ C''} {G : C'' ⥤ C'}

/-- The composite cell `β ≫ R'(η Lc) ≫ κ (Lc' Lc)` (generic). -/
def tailβ (β : R ⋙ Ld ⟶ Lc ⋙ R') (η : 𝟭 C' ⟶ Lc' ⋙ G) (κ : G ⋙ R' ≅ R'') : R ⋙ Ld ⟶ (Lc ⋙ Lc') ⋙ R'' :=
  β ≫ Functor.whiskerLeft Lc (Functor.whiskerRight η R' ≫ Functor.whiskerLeft Lc' κ.hom)

theorem tailβ_app (β : R ⋙ Ld ⟶ Lc ⋙ R') (η : 𝟭 C' ⟶ Lc' ⋙ G) (κ : G ⋙ R' ≅ R'') (X : C) :
    (tailβ β η κ).app X = β.app X ≫ R'.map (η.app (Lc.obj X)) ≫ κ.hom.app (Lc'.obj (Lc.obj X)) := rfl

end TailGen

section PrSq

end PrSq

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkK =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C bridges): `cptTr` and `openKeyIso` in aligned HEq form

* generic HEq congruences `comp_heq_gen`, `map_heq_gen2`, `app_heq_gen` (subst/cases proofs);
* **`cptTr_heq_gen`**: for `c : Cpt f`, `d : CptIso c c` and HEq-equal names for their fields,
  `(cptTr d).hom.app F` is HEq to `bcMorSq ≫ R^q.map (X := ..) (Y := ..) (bcCell.app ≫ i_*(T F))`;
* **`cptTr_bc_heq`**: its instance at `cptIsoBC d0 eY hg` in the `bcSP/bcSZ/bcI/bcJ/pullback.snd` names of
  `okFaceC_al`;
* **`okA_heq`**: `openKeyIso` in the aligned form of `okFaceC_al` (`R^q.map` with `okOuter`'s binder objects).
Every `rfl`/`HEq.rfl` congruence argument is `(by exact ..)` so it is elaborated after the expected type fixes all
implicit arguments (kb/lean_kernel_rderived_mismatch.md, addendum s37).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

universe u

section Gen

variable {C : Type*} [Category C] {D : Type*} [Category D]

theorem comp_heq_gen {P M N P' M' N' : D} (b : P ⟶ M) (u : M ⟶ N) (b' : P' ⟶ M') (u' : M' ⟶ N')
    (hP : P = P') (hM : M = M') (hN : N = N') (hb : HEq b b') (hu : HEq u u') : HEq (b ≫ u) (b' ≫ u') := by
  subst hP hM hN; cases hb; cases hu; rfl

theorem map_heq_gen2 (G G' : C ⥤ D) (hG : G = G') {A B A' B' : C} (f : A ⟶ B) (f' : A' ⟶ B')
    (hA : A = A') (hB : B = B') (hf : HEq f f') : HEq (G.map f) (G'.map f') := by
  subst hG hA hB; cases hf; rfl

theorem app_heq_gen {F G F' G' : C ⥤ D} (η : F ⟶ G) (η' : F' ⟶ G') (hF : F = F') (hG : G = G')
    (hη : HEq η η') {X X' : C} (hX : X = X') : HEq (η.app X) (η'.app X') := by
  subst hF hG hX; cases hη; rfl

end Gen

section GenB2

end GenB2

section BC

end BC

section OpenKey

end OpenKey

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_AsmG =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: generic pasting for the `keyIso` σ-square

* **`closedPaste`**: the closed square at `N0` (`closedGen_sigma`) followed by `closedGen_natural` along `y`;
* **`keyAsm_gen`**: `keyIso = cl ≪≫ I.mapIso xin` is σ-equivariant if the closed square (`hCl`) and the inner
  face (`hIn`) are, via naturality of the base change cell `β`.
-/

set_option autoImplicit false

open CategoryTheory

namespace RamanujanPetersson.EtArithA

section PasteGen

variable {T : Type*} [Category T] {Zc : Type*} [Category Zc] {Pc : Type*} [Category Pc]
  {Pa : Type*} [Category Pa] (I : Zc ⥤ Pc) (RZ : T ⥤ Zc) (R' : Pa ⥤ Pc)

/-- Closed square at `N0` pasted with naturality along `y`. -/
theorem closedPaste {X0 X1 : Pc} {M0 : Zc} {N1 N2 N3 : T} {Q1 Q2 Q3 : Pa}
    (a : X0 ⟶ X1) (b : X1 ⟶ I.obj M0) (t0 : M0 ⟶ RZ.obj N1) (x : N1 ⟶ N2) (y : N2 ⟶ N3)
    (v1 : X0 ⟶ R'.obj Q1) (x' : Q1 ⟶ Q2) (y' : Q2 ⟶ Q3)
    (g1 : R'.obj Q2 ⟶ I.obj (RZ.obj N2)) (g2 : R'.obj Q3 ⟶ I.obj (RZ.obj N3))
    (h1 : a ≫ b ≫ I.map (t0 ≫ RZ.map x) = v1 ≫ R'.map x' ≫ g1)
    (h2 : g1 ≫ I.map (RZ.map y) = R'.map y' ≫ g2) :
    a ≫ b ≫ I.map (t0 ≫ RZ.map (x ≫ y)) = v1 ≫ R'.map (x' ≫ y') ≫ g2 := by
  simp only [Functor.map_comp, Category.assoc] at h1 ⊢
  rw [reassoc_of% h1, h2]

end PasteGen

section AsmGen

variable {A : Type*} [Category A] {B : Type*} [Category B]
  (PP : A ⥤ A) (I : B ⥤ A) (PZ : B ⥤ B) (β : I ⋙ PP ⟶ PZ ⋙ I)

/-- **Assembly**: closed square + inner face give the σ-square of `cl ≪≫ I.mapIso xin`. -/
theorem keyAsm_gen {K0 K0' : A} {M M' E E' : B} (cl : K0 ≅ I.obj M) (cl' : K0' ≅ I.obj M')
    (xin : M ≅ E) (xin' : M' ≅ E') (u : PZ.obj E ⟶ E') (t : PZ.obj M ⟶ M') (v : PP.obj K0 ⟶ K0')
    (hIn : PZ.map xin.hom ≫ u = t ≫ xin'.hom)
    (hCl : PP.map cl.hom ≫ β.app M ≫ I.map t = v ≫ cl'.hom) :
    PP.map (cl ≪≫ I.mapIso xin).hom ≫ β.app E ≫ I.map u = v ≫ (cl' ≪≫ I.mapIso xin').hom := by
  have hn := β.naturality xin.hom
  simp only [Functor.comp_map] at hn
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, ← I.map_comp, hIn, I.map_comp, reassoc_of% hCl]

end AsmGen

end RamanujanPetersson.EtArithA


end

-- ===== S4.Def_RP_EtArith_A_KsSigA =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: helpers for the σ-square of `keyIso`

* `keyAsm_gen2`: `keyAsm_gen` with `v = v1 ≫ v2` (right-associated);
* `tM_eq`: the two spellings of `T_M` agree (congruence, cheap kernel);
* `keyIso_eq'`: `keyIso` as `closedKeyIso ≪≫ i_*(ε⁻¹ ≪≫ j_!(pullIsoRes⁻¹ ≪≫ openKeyIso))` (`rfl`, any instance);
* (`keySigma` itself is in `KsSig`): `eP^*(keyIso F) ≫ bcCell.app (j_! RSh F) ≫ i_*(trJ.app ≫ j_!(cptTr.app F)) =
  bcMorSq' ≫ R'.map (bcCell'.app N0 ≫ prodI_*(TP.hom.app F)) ≫ keyIso (σX^*F)` (σ-data as hypotheses).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section AsmGen2

variable {A : Type*} [Category A] {B : Type*} [Category B]
  (PP : A ⥤ A) (I : B ⥤ A) (PZ : B ⥤ B) (β : I ⋙ PP ⟶ PZ ⋙ I)

theorem keyAsm_gen2 {K0 K1 K0' : A} {M M' E E' : B} (cl : K0 ≅ I.obj M) (cl' : K0' ≅ I.obj M')
    (xin : M ≅ E) (xin' : M' ≅ E') (u : PZ.obj E ⟶ E') (t : PZ.obj M ⟶ M') (v1 : PP.obj K0 ⟶ K1)
    (v2 : K1 ⟶ K0') (hIn : PZ.map xin.hom ≫ u = t ≫ xin'.hom)
    (hCl : PP.map cl.hom ≫ β.app M ≫ I.map t = v1 ≫ v2 ≫ cl'.hom) :
    PP.map (cl ≪≫ I.mapIso xin).hom ≫ β.app E ≫ I.map u = v1 ≫ v2 ≫ (cl' ≪≫ I.mapIso xin').hom := by
  have h := keyAsm_gen PP I PZ β cl cl' xin xin' u t (v1 ≫ v2) hIn (by rw [hCl, Category.assoc])
  rwa [Category.assoc] at h

end AsmGen2

section KeyEq

end KeyEq

section TMeq

end TMeq

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_OkFC =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA (face C, step 5): face C in `openKeyIso` / `cptTr` form

**`okFaceC`**: `σY^*(openKeyIso F).hom ≫ (cptTr dbc q).hom.app F = sqQ.app ≫ j^*(T_M) ≫ (openKeyIso σX^*F).hom`,
with `T_M` written over `prZ` (the form produced by `closedGen_sigma`). Proof: an HEq chain from `okA_heq`,
`cptTr_bc_heq` and `okFaceC_al`; every congruence argument is `(by exact ..)` (kb addendum s37).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section GenH

variable {X Y Xs Ys : Scheme.{u}}

/-- `bcMorSq` with propositionally equal `h`, `h'` (HEq; subst proof). -/
theorem bcMorSq_heq_h (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) {h h2 : X ⟶ Y} {h' h2' : Xs ⟶ Ys}
    (w : h' ≫ ιY = ιX ≫ h) (w2 : h2' ≫ ιY = ιX ≫ h2) (hh : h = h2) (hh' : h' = h2') (q : ℕ)
    (G : EtSh Λ X) : HEq (bcMorSq Λ ιX ιY h h' w q G) (bcMorSq Λ ιX ιY h2 h2' w2 q G) := by
  subst hh hh'; rfl

end GenH

section FaceC

end FaceC

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_InF =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: the inner face of the `keyIso` σ-square, generic form

`keyIso` contains `(asIso ε_M).symm ≪≫ L.mapIso ((e.app M).symm ≪≫ o)` (`ε` = counit of `L ⊣ R'`, `e : R ≅ R'`,
`o` = `openKeyIso`). **`innerFace_gen`**: if the counit `εP` of `L ⊣ R` is `L.map e.hom ≫ ε` (`hP`), satisfies the
`trJ` compatibility `hε` at `M`, and face C holds (`hC`), then that piece is σ-equivariant (with `t` = `T_M`).
-/

set_option autoImplicit false

open CategoryTheory

namespace RamanujanPetersson.EtArithA

section InnerGen

variable {C : Type*} [Category C] {D : Type*} [Category D] {L : D ⥤ C} {R R' : C ⥤ D}
  (adj : L ⊣ R') (adjP : L ⊣ R) (e : R ≅ R')
  (hP : ∀ N : C, adjP.counit.app N = L.map (e.hom.app N) ≫ adj.counit.app N)
  (PZ : C ⥤ C) (PX : D ⥤ D) (tJ : L ⋙ PZ ≅ PX ⋙ L) (sq : R ⋙ PX ≅ PZ ⋙ R)

theorem keyX_eq (N : C) {H : D} (o : R.obj N ≅ H) [IsIso (adj.counit.app N)] :
    ((asIso (adj.counit.app N)).symm ≪≫ L.mapIso ((e.app N).symm ≪≫ o)).hom =
      (L.mapIso (e.app N) ≪≫ asIso (adj.counit.app N)).inv ≫ L.map o.hom := by
  simp

include hP in
/-- **Inner face, generic**: the `ε⁻¹ ≫ L(e⁻¹ ≫ o)` piece of `keyIso` commutes with the σ-transports. -/
theorem innerFace_gen {M M' : C} {G G' : D} [IsIso (adj.counit.app M)] [IsIso (adj.counit.app M')]
    (hε : PZ.map (adjP.counit.app M) =
      tJ.hom.app (R.obj M) ≫ L.map (sq.hom.app M) ≫ adjP.counit.app (PZ.obj M))
    (o : R.obj M ≅ G) (o' : R.obj M' ≅ G') (c : PX.obj G ⟶ G') (t : PZ.obj M ⟶ M')
    (hC : PX.map o.hom ≫ c = sq.hom.app M ≫ R.map t ≫ o'.hom) :
    PZ.map ((asIso (adj.counit.app M)).symm ≪≫ L.mapIso ((e.app M).symm ≪≫ o)).hom ≫ tJ.hom.app G ≫
        L.map c =
      t ≫ ((asIso (adj.counit.app M')).symm ≪≫ L.mapIso ((e.app M').symm ≪≫ o')).hom := by
  rw [keyX_eq adj e, keyX_eq adj e]
  have h1 : (L.mapIso (e.app M) ≪≫ asIso (adj.counit.app M)).hom = adjP.counit.app M := by
    rw [hP]; rfl
  have h2 : (L.mapIso (e.app M') ≪≫ asIso (adj.counit.app M')).hom = adjP.counit.app M' := by
    rw [hP]; rfl
  rw [← cancel_epi (PZ.map (L.mapIso (e.app M) ≪≫ asIso (adj.counit.app M)).hom)]
  rw [← PZ.map_comp_assoc, Iso.hom_inv_id_assoc]
  have hn := tJ.hom.naturality o.hom
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, ← L.map_comp, hC, h1, hε]
  have hc := adjP.counit.naturality t
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at hc
  rw [← h2] at hc
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hc, Iso.hom_inv_id_assoc]

end InnerGen

end RamanujanPetersson.EtArithA


end

-- ===== S4.Def_RP_EtArith_A_KsCon =====
section

/-!
# S4-EtArith-A, part KEY-SIGMA: the concrete σ-square of `keyIso` in `extTr` form

* `lhsC_gen`, `rhsC_gen`: two category-level reassociation / congruence helpers;
* `extTrP_eq`: `(extTr dP).hom.app F` = `bcCell(prSZ, sigP, prodI, prodI).app (prodJ_! F) ≫ prodI_*(trJ dP .app F)`
  at the `keySigma` object spellings (HEq congruence, cheap kernel);
* **`keySigmaC`**: for σ-data `d0 : CptIso c0 c0`, `dd : CptIso d d` over a common `σ_S` and
  `dbc = cptIsoBC d0 dd.eX hg`, `dP = cptIsoProd d0 dd hB`:
  `σ_Pd^*(keyIso F) ≫ extTr dd .app (R^q F) ≫ d.ext(cptTr dbc .app F) =
   bcMorSq(sigP, σ_Pd) ≫ R^q snd_*(extTr dP .app F) ≫ keyIso (σ_X^* F)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray

universe u

section CGen

variable {C D E : Type*} [Category C] [Category D] [Category E]

theorem lhsC_gen (L : C ⥤ D) (P : D ⥤ E) {A B : E} {X' : D} {Y Z : C}
    (k : A ⟶ B) (u : B ⟶ P.obj X') (v : X' ⟶ L.obj Y) (w : Y ⟶ Z) :
    k ≫ (u ≫ P.map v) ≫ (L ⋙ P).map w = k ≫ u ≫ P.map (v ≫ L.map w) := by
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]

theorem rhsC_gen (R : C ⥤ D) {A T : D} {X Y : C} (b : A ⟶ R.obj X) (m m' : X ⟶ Y) (hm : m = m')
    (k : R.obj Y ⟶ T) : b ≫ R.map m ≫ k = b ≫ R.map m' ≫ k := by rw [hm]

end CGen

section KsCon

end KsCon

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KnGen =====
section

/-!
# S4-EtArith-A, part P5d: generic naturality lemmas for `keyIso`

Category-level shapes of the two halves of `keyIso` (EtLeray_Key):
* `openNat_gen`: naturality of `θ (Pi (Lj F)) ≫ Rs.map (β.app (Lj F) ≫ Ib.map ((γ F).hom ≫ Jb.map (δ.app F)))`
  (the shape of `openKeyIso_hom_eq`) from the naturality of `θ`, `β`, `κ = γ⁻¹` and `δ`;
* `keyNat_gen`: naturality of `cl ≪≫ I.mapIso ((asIso (ε.app M)).symm ≪≫ L.mapIso ((ρ.app M).symm ≪≫ op))`
  (the shape of `keyIso`) from the naturality of `cl` and `op`.
-/

set_option autoImplicit false

open CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithA

section OpenNat

variable {𝒳 𝒩 𝒜 𝒵 𝒴 𝒜' 𝒩' : Type*} [Category 𝒳] [Category 𝒩] [Category 𝒜] [Category 𝒵]
  [Category 𝒴] [Category 𝒜'] [Category 𝒩']

theorem openNat_gen (Lj : 𝒳 ⥤ 𝒩) (Pi : 𝒩 ⥤ 𝒜) (Rp : 𝒜 ⥤ 𝒵) (Pd : 𝒵 ⥤ 𝒴) (PmP : 𝒜 ⥤ 𝒜') (Rs : 𝒜' ⥤ 𝒴)
    (PmZ : 𝒩 ⥤ 𝒩') (Ib : 𝒩' ⥤ 𝒜') (Pid : 𝒳 ⥤ 𝒳) (Jb : 𝒳 ⥤ 𝒩')
    (θ : ∀ G : 𝒜, Pd.obj (Rp.obj G) ⟶ Rs.obj (PmP.obj G))
    (hθ : ∀ {G G' : 𝒜} (φ : G ⟶ G'), Pd.map (Rp.map φ) ≫ θ G' = θ G ≫ Rs.map (PmP.map φ))
    (β : Pi ⋙ PmP ⟶ PmZ ⋙ Ib) (κ : Pid ⋙ Jb ⟶ Lj ⋙ PmZ)
    (γ : ∀ F : 𝒳, PmZ.obj (Lj.obj F) ≅ Jb.obj (Pid.obj F)) (hγ : ∀ F : 𝒳, (γ F).inv = κ.app F)
    (δ : Pid ⟶ 𝟭 𝒳) {F F' : 𝒳} (a : F ⟶ F') :
    Pd.map (Rp.map (Pi.map (Lj.map a))) ≫
        (θ (Pi.obj (Lj.obj F')) ≫ Rs.map (β.app (Lj.obj F') ≫ Ib.map ((γ F').hom ≫ Jb.map (δ.app F')))) =
      (θ (Pi.obj (Lj.obj F)) ≫ Rs.map (β.app (Lj.obj F) ≫ Ib.map ((γ F).hom ≫ Jb.map (δ.app F)))) ≫
        Rs.map (Ib.map (Jb.map a)) := by
  have hβ := β.naturality (Lj.map a)
  have hκ := κ.naturality a
  have hδ := δ.naturality a
  simp only [Functor.comp_map, Functor.id_map] at hβ hκ hδ
  have hg : PmZ.map (Lj.map a) ≫ (γ F').hom = (γ F).hom ≫ Jb.map (Pid.map a) := by
    rw [← cancel_epi (γ F).inv, ← Category.assoc, Iso.inv_hom_id_assoc, hγ, ← hκ, Category.assoc, ← hγ,
      Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, hθ, Category.assoc, ← Rs.map_comp, Category.assoc, ← Rs.map_comp]
  congr 2
  rw [reassoc_of% hβ, ← Ib.map_comp, reassoc_of% hg, ← Jb.map_comp, hδ]
  simp only [Functor.map_comp, Category.assoc]

end OpenNat

section KeyNat

variable {𝒵 𝒬 𝒴 : Type*} [Category 𝒵] [Category 𝒬] [Category 𝒴]

theorem keyNat_gen (I : 𝒵 ⥤ 𝒬) (L : 𝒴 ⥤ 𝒵) (Rs Pj : 𝒵 ⥤ 𝒴) (ε : Rs ⋙ L ⟶ 𝟭 𝒵) (ρ : Pj ≅ Rs)
    {M M' : 𝒵} (m : M ⟶ M') {E E' : 𝒬} (e : E ⟶ E') {T T' : 𝒴} (t : T ⟶ T')
    (cl : E ≅ I.obj M) (cl' : E' ≅ I.obj M') (hcl : cl.hom ≫ I.map m = e ≫ cl'.hom)
    (op : Pj.obj M ≅ T) (op' : Pj.obj M' ≅ T') (hop : Pj.map m ≫ op'.hom = op.hom ≫ t)
    [IsIso (ε.app M)] [IsIso (ε.app M')] :
    (cl ≪≫ I.mapIso ((asIso (ε.app M)).symm ≪≫ L.mapIso ((ρ.app M).symm ≪≫ op))).hom ≫ I.map (L.map t) =
      e ≫ (cl' ≪≫ I.mapIso ((asIso (ε.app M')).symm ≪≫ L.mapIso ((ρ.app M').symm ≪≫ op'))).hom := by
  have hε := ε.naturality m
  simp only [Functor.comp_map, Functor.id_map] at hε
  have h1 : inv (ε.app M) ≫ L.map (Rs.map m) = m ≫ inv (ε.app M') := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← hε, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have h2 : ρ.inv.app M ≫ Pj.map m = Rs.map m ≫ ρ.inv.app M' := (ρ.inv.naturality m).symm
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, Iso.app_inv, Category.assoc]
  rw [← reassoc_of% hcl, ← I.map_comp, ← I.map_comp, ← reassoc_of% h1, ← L.map_comp, ← reassoc_of% h2, hop]
  simp only [Functor.map_comp, Category.assoc]

end KeyNat

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KnGen2 =====
section

/-!
# S4-EtArith-A, part P5d: rewrite-free wrappers of the `keyIso` naturality shapes

The concrete pieces (`openKeyIso`, `closedKeyIso`, `keyIso`) enter as variables with an equation to the
generic shape, so the instances need no `rw` on the large concrete goals (each `rw` re-checks the goal):
* `openNat_gen'`: `openNat_gen` (target functor `(Jb ⋙ Ib) ⋙ Rs`) for `O F = θ .. ≫ Rs.map (β.app .. ≫ Ib.map ((γ F).hom ≫ Jb.map (δ.app F)))`;
* `closedNat_gen`: a naturality square transported along equations of its two isos (`Lj ⋙ Pp` vs nested);
* `keyNat_gen'`: `keyNat_gen` for `K = cl ≪≫ I.mapIso (..)`.
-/

set_option autoImplicit false

open CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithA

section OpenNat2

variable {𝒳 𝒩 𝒜 𝒵 𝒴 𝒜' 𝒩' : Type*} [Category 𝒳] [Category 𝒩] [Category 𝒜] [Category 𝒵]
  [Category 𝒴] [Category 𝒜'] [Category 𝒩']

theorem openNat_gen' (Lj : 𝒳 ⥤ 𝒩) (Pi : 𝒩 ⥤ 𝒜) (Rp : 𝒜 ⥤ 𝒵) (Pd : 𝒵 ⥤ 𝒴) (PmP : 𝒜 ⥤ 𝒜') (Rs : 𝒜' ⥤ 𝒴)
    (PmZ : 𝒩 ⥤ 𝒩') (Ib : 𝒩' ⥤ 𝒜') (Pid : 𝒳 ⥤ 𝒳) (Jb : 𝒳 ⥤ 𝒩')
    (θ : ∀ G : 𝒜, Pd.obj (Rp.obj G) ⟶ Rs.obj (PmP.obj G))
    (hθ : ∀ {G G' : 𝒜} (φ : G ⟶ G'), Pd.map (Rp.map φ) ≫ θ G' = θ G ≫ Rs.map (PmP.map φ))
    (β : Pi ⋙ PmP ⟶ PmZ ⋙ Ib) (κ : Pid ⋙ Jb ⟶ Lj ⋙ PmZ)
    (γ : ∀ F : 𝒳, PmZ.obj (Lj.obj F) ≅ Jb.obj (Pid.obj F)) (hγ : ∀ F : 𝒳, (γ F).inv = κ.app F)
    (δ : Pid ⟶ 𝟭 𝒳) (O : ∀ F : 𝒳, Pd.obj (Rp.obj (Pi.obj (Lj.obj F))) ⟶ ((Jb ⋙ Ib) ⋙ Rs).obj F)
    (hO : ∀ F : 𝒳, O F = θ (Pi.obj (Lj.obj F)) ≫ Rs.map (β.app (Lj.obj F) ≫ Ib.map ((γ F).hom ≫ Jb.map (δ.app F))))
    {F F' : 𝒳} (a : F ⟶ F') :
    Pd.map (Rp.map (Pi.map (Lj.map a))) ≫ O F' = O F ≫ ((Jb ⋙ Ib) ⋙ Rs).map a := by
  rw [hO, hO]
  exact openNat_gen Lj Pi Rp Pd PmP Rs PmZ Ib Pid Jb θ hθ β κ γ hγ δ a

end OpenNat2

section NatEq

variable {𝒵 𝒬 𝒴 : Type*} [Category 𝒵] [Category 𝒬] [Category 𝒴]

theorem closedNat_gen {𝒳 𝒩 𝒜 : Type*} [Category 𝒳] [Category 𝒩] [Category 𝒜] (Lj : 𝒳 ⥤ 𝒩) (Pp : 𝒩 ⥤ 𝒜)
    (R : 𝒜 ⥤ 𝒬) (I : 𝒵 ⥤ 𝒬) {F F' : 𝒳} (a : F ⟶ F') {M M' : 𝒵} (m : M ⟶ M')
    (cl : R.obj ((Lj ⋙ Pp).obj F) ≅ I.obj M) (cl' : R.obj ((Lj ⋙ Pp).obj F') ≅ I.obj M')
    (cl₁ : R.obj (Pp.obj (Lj.obj F)) ≅ I.obj M) (cl₁' : R.obj (Pp.obj (Lj.obj F')) ≅ I.obj M')
    (h : cl = cl₁) (h' : cl' = cl₁') (hn : cl₁.hom ≫ I.map m = R.map (Pp.map (Lj.map a)) ≫ cl₁'.hom) :
    cl.hom ≫ I.map m = R.map ((Lj ⋙ Pp).map a) ≫ cl'.hom := by
  subst h h'
  exact hn

theorem keyNat_gen' (I : 𝒵 ⥤ 𝒬) (L : 𝒴 ⥤ 𝒵) (Rs Pj : 𝒵 ⥤ 𝒴) (ε : Rs ⋙ L ⟶ 𝟭 𝒵) (ρ : Pj ≅ Rs)
    {M M' : 𝒵} (m : M ⟶ M') {E E' : 𝒬} (e : E ⟶ E') {T T' : 𝒴} (t : T ⟶ T')
    (cl : E ≅ I.obj M) (cl' : E' ≅ I.obj M') (hcl : cl.hom ≫ I.map m = e ≫ cl'.hom)
    (op : Pj.obj M ≅ T) (op' : Pj.obj M' ≅ T') (hop : Pj.map m ≫ op'.hom = op.hom ≫ t)
    [IsIso (ε.app M)] [IsIso (ε.app M')] (K : E ≅ (L ⋙ I).obj T) (K' : E' ≅ (L ⋙ I).obj T')
    (hK : K = cl ≪≫ I.mapIso ((asIso (ε.app M)).symm ≪≫ L.mapIso ((ρ.app M).symm ≪≫ op)))
    (hK' : K' = cl' ≪≫ I.mapIso ((asIso (ε.app M')).symm ≪≫ L.mapIso ((ρ.app M').symm ≪≫ op'))) :
    K.hom ≫ (L ⋙ I).map t = e ≫ K'.hom := by
  subst hK hK'
  exact keyNat_gen I L Rs Pj ε ρ m e t cl cl' hcl op op' hop

end NatEq

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_KeyMI =====
section

/-!
# S4-EtArith-A, part P5e (step E3): the morphism identity behind `hcLerayEquiv_arithHc`

* `miGen`: from `P(κ) ≫ e ≫ G(c) = b ≫ R(r) ≫ κ'` and `κ' ≫ G(s) = R(t) ≫ κ`,
  `e ≫ G(c ≫ s) ≫ κ⁻¹ = P(κ⁻¹) ≫ b ≫ R(r ≫ t)`;
* **`keyMI`**: with `R = rshriekW dbc q W`, `κ = keyIso q W.G`:
  `extTrApp dd R.G ≫ d.ext(R.φ) ≫ κ⁻¹ = σ_P^*(κ⁻¹) ≫ bcMorSq(dP.eP, dd.eP) ≫ R^q π_*(extTrApp dP W.G ≫ prod.ext(W.φ))`
  (`keySigmaC` + `keyIso_natural` at `a := W.φ`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

universe u

section MIGen

variable {D D' D'' : Type*} [Category D] [Category D'] [Category D'']

theorem miGen (P : D ⥤ D) (G : D' ⥤ D) (R : D'' ⥤ D) {X1 X2 X3 : D'} {Y1 Y2 Y3 : D''}
    (κ : R.obj Y3 ≅ G.obj X3) (κ' : R.obj Y2 ≅ G.obj X2) (e : P.obj (G.obj X3) ⟶ G.obj X1)
    (c : X1 ⟶ X2) (s : X2 ⟶ X3) (b : P.obj (R.obj Y3) ⟶ R.obj Y1) (r : Y1 ⟶ Y2) (t : Y2 ⟶ Y3)
    (h1 : P.map κ.hom ≫ e ≫ G.map c = b ≫ R.map r ≫ κ'.hom) (h2 : κ'.hom ≫ G.map s = R.map t ≫ κ.hom) :
    e ≫ G.map (c ≫ s) ≫ κ.inv = P.map κ.inv ≫ b ≫ R.map (r ≫ t) := by
  rw [← cancel_epi (P.map κ.hom)]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% h1, reassoc_of% h2, Iso.hom_inv_id,
    Category.comp_id, Iso.map_hom_inv_id_assoc]

end MIGen

section KeyMI

end KeyMI

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_TrBcB =====
section

/-!
# S4-EtArith-A, part P5a(ii): dimension shift on cocycle classes

* `cls_isoSc'_hom`, `cls_isoSc'_inv`, `cls_scHomologyMap`: classes of cocycles under `homologyIsoSc'` and
  `ShortComplex.homologyMap`;
* **`midIso_cls`**, **`dsIso_cls`**: the dimension shift `dsIso P R q` sends the class of a cocycle `k` of
  `R (shCx P)` in degree `q + 1` to the class of the same `k` in `R P`, degree `q + 2`;
* `shPresMap eC P : eC (shCx P) ⟶ shCx (ePres eC P)` (identity in each degree), a lift of `eQc eC P`;
  **`rder_eQc_cls`**: `R'^(q+1) (eQc eC P)` on classes of cocycles is the identity.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C1

universe v u v' u' v'' u'' v''' u'''

section Cls

variable {E : Type*} [Category E] [Abelian E] (K : CochainComplex E ℕ)

/-- The class of a cocycle under `homologyIsoSc'`. -/
@[reassoc]
theorem cls_isoSc'_hom (i j k : ℕ) (hi : (ComplexShape.up ℕ).prev j = i)
    (hk : (ComplexShape.up ℕ).next j = k) {A : E} (x : A ⟶ K.X j) (hx : x ≫ K.d j k = 0) :
    K.liftCycles x k hk hx ≫ K.homologyπ j ≫ (K.homologyIsoSc' i j k hi hk).hom =
      (K.sc' i j k).liftCycles x hx ≫ (K.sc' i j k).homologyπ := by
  rw [HomologicalComplex.π_homologyIsoSc'_hom, ← Category.assoc]
  congr 1
  rw [← cancel_mono (K.sc' i j k).iCycles, Category.assoc, HomologicalComplex.cyclesIsoSc'_hom_iCycles]
  exact (K.liftCycles_i x k hk hx).trans ((K.sc' i j k).liftCycles_i x hx).symm

/-- The class of a cocycle under `(homologyIsoSc')⁻¹`. -/
@[reassoc]
theorem cls_isoSc'_inv (i j k : ℕ) (hi : (ComplexShape.up ℕ).prev j = i)
    (hk : (ComplexShape.up ℕ).next j = k) {A : E} (x : A ⟶ K.X j) (hx : x ≫ K.d j k = 0) :
    (K.sc' i j k).liftCycles x hx ≫ (K.sc' i j k).homologyπ ≫ (K.homologyIsoSc' i j k hi hk).inv =
      K.liftCycles x k hk hx ≫ K.homologyπ j := by
  rw [HomologicalComplex.π_homologyIsoSc'_inv, ← Category.assoc]
  congr 1
  rw [← cancel_mono (K.iCycles j), Category.assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  exact ((K.sc' i j k).liftCycles_i x hx).trans (K.liftCycles_i x k hk hx).symm

/-- The class of a cocycle under `ShortComplex.homologyMap`. -/
@[reassoc]
theorem cls_scHomologyMap {S S' : ShortComplex E} (φ : S ⟶ S') {A : E} (x : A ⟶ S.X₂) (hx : x ≫ S.g = 0)
    (hx' : (x ≫ φ.τ₂) ≫ S'.g = 0) :
    S.liftCycles x hx ≫ S.homologyπ ≫ ShortComplex.homologyMap φ = S'.liftCycles (x ≫ φ.τ₂) hx' ≫ S'.homologyπ := by
  rw [ShortComplex.homologyπ_naturality, ShortComplex.liftCycles_comp_cyclesMap_assoc]

/-- `liftCycles` only depends on the morphism. -/
theorem lc_congr {A : E} (i j : ℕ) (hj : (ComplexShape.up ℕ).next i = j) {a b : A ⟶ K.X i} (h : a = b)
    (ha : a ≫ K.d i j = 0) (hb : b ≫ K.d i j = 0) : K.liftCycles a j hj ha = K.liftCycles b j hj hb := by
  subst h; rfl

end Cls

section Mid

end Mid

section Sh

end Sh

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_LerA =====
section

/-!
# S4-EtArith-A, part P5b(i): the one-row Leray isomorphism is natural in the source `A`

For `u : A' ⟶ A`, `lerayRowEquiv_{A'} (u ∘ x) = L u ∘ lerayRowEquiv_A x` (left composition in `Ext`):
`edge_natA`, `row1Coker_natA`, `rowEquiv_natA`, **`lerayRowEquiv_natA`**.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtLeray

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [PreservesFiniteLimits R] [EnoughInjectives C]
variable {A A' : D} (u : A' ⟶ A)

omit [R.Additive] [PreservesFiniteLimits R] [EnoughInjectives C] in
/-- The edge map is natural in `A`. -/
theorem edge_natA (N : C) (n : ℕ) (x : Ext A (R.obj N) n) :
    edge adj A' N n ((Ext.mk₀ u).comp x (zero_add n)) =
      (Ext.mk₀ (L.map u)).comp (edge adj A N n x) (zero_add n) := by
  rw [edge_apply, edge_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArCore =====
section

/-!
# S4-EtArith-A, part P5e (step E4): the Frobenius core of `hcLerayEquiv_arithHc` (`Ext` form)

* `arCoreGen` (generic `Ext` algebra): from the morphism identity `a ≫ κ⁻¹ = P₁(κ⁻¹) ≫ b ≫ r`, the
  naturality `L₀(x ∘ r) = L₁(x) ∘ T` and the transport `L₁((U₁ ∘ P₁ x) ∘ b) = U₂ ∘ P₂(L₀ x)`:
  `L₀(((U₁ ∘ P₁ y) ∘ a) ∘ κ⁻¹) = (U₂ ∘ P₂(L₀(y ∘ κ⁻¹))) ∘ T`;
* **`arithCore`**: the instance with `L₀ = lerayPushEquiv` body at `N₀ = prod.ext W.G`, `a`, `T` the `arithE_eq`
  morphisms of `rshriekW dbc i W` (on `d.P`) and `W` (on `(c0.prod d).P`), from `keyMI`, `lerayPushE_nat`
  and `lerayPushEquiv_transport` (σ-square `sig_wg'`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

universe w u

section CoreGen

variable {C1 C2 : Type*} [Category C1] [Abelian C1] [HasExt.{w} C1] [Category C2] [Abelian C2]
  [HasExt.{w} C2] (P1 : C1 ⥤ C1) [P1.Additive] [PreservesFiniteLimits P1] [PreservesFiniteColimits P1]
  (P2 : C2 ⥤ C2) [P2.Additive] [PreservesFiniteLimits P2] [PreservesFiniteColimits P2]

theorem arCoreGen {u1 B E M M0 : C1} {u2 N0 : C2} {m i : ℕ} (U1 : u1 ⟶ P1.obj u1) (U2 : u2 ⟶ P2.obj u2)
    (e : P1.obj B ⟶ E) (g : E ⟶ B) (κi : B ⟶ M0) (b : P1.obj M0 ⟶ M) (r : M ⟶ M0) (T : P2.obj N0 ⟶ N0)
    (L0 : Ext.{w} u1 M0 m ≃+ Ext.{w} u2 N0 (m + i)) (L1 : Ext.{w} u1 M m ≃+ Ext.{w} u2 (P2.obj N0) (m + i))
    (hMI : e ≫ g ≫ κi = P1.map κi ≫ b ≫ r)
    (hNat : ∀ x : Ext.{w} u1 M m, L0 (x.comp (Ext.mk₀ r) (add_zero m)) = (L1 x).comp (Ext.mk₀ T) (add_zero _))
    (hTr : ∀ x : Ext.{w} u1 M0 m, L1 (((Ext.mk₀ U1).comp (x.mapExactFunctor P1) (zero_add m)).comp (Ext.mk₀ b)
      (add_zero m)) = (Ext.mk₀ U2).comp ((L0 x).mapExactFunctor P2) (zero_add _))
    (y : Ext.{w} u1 B m) :
    L0 ((((Ext.mk₀ U1).comp (y.mapExactFunctor P1) (zero_add m)).comp (Ext.mk₀ (e ≫ g)) (add_zero m)).comp
        (Ext.mk₀ κi) (add_zero m)) =
      ((Ext.mk₀ U2).comp ((L0 (y.comp (Ext.mk₀ κi) (add_zero m))).mapExactFunctor P2) (zero_add _)).comp
        (Ext.mk₀ T) (add_zero _) := by
  have hX : (((Ext.mk₀ U1).comp (y.mapExactFunctor P1) (zero_add m)).comp (Ext.mk₀ (e ≫ g)) (add_zero m)).comp
        (Ext.mk₀ κi) (add_zero m) = (((Ext.mk₀ U1).comp ((y.comp (Ext.mk₀ κi) (add_zero m)).mapExactFunctor P1)
          (zero_add m)).comp (Ext.mk₀ b) (add_zero m)).comp (Ext.mk₀ r) (add_zero m) := by
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, Category.assoc, hMI]
  rw [hX, hNat, hTr]

end CoreGen

section ArCore

end ArCore

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArEw =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5c, kernel helper): `Ew` and `comm4`

* `Ew e a = e a`: an `H`-isomorphism as a plain function. Statements spelled with `Ew` do not carry the `Add`
  instances of the `Ext` groups as subterms, so the kernel does not re-check them in each statement
  (laptop kernel: the E5 core statement drops from 8.2 s to 2.6 s).
* `comm4`: the generic function-level square used for the E5 core.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ]

/-- `H`-isomorphisms as plain functions: hides the `Add` instances from statements (kernel cost). -/
def Ew {X1 Y1 : Scheme.{u}} {F : EtSh Λ X1} {G : EtSh Λ Y1} {n k : ℕ} (e : H Λ F n ≃+ H Λ G k)
    (a : H Λ F n) : H Λ G k := e a

theorem comm4 {α β γ : Sort*} {AD AD' : α → α} {HI HI' : α → β} {LP LP' : β → γ} {AP AP' : γ → γ}
    (hAD : ∀ a, AD a = AD' a) (hHI : ∀ a, HI a = HI' a) (hLP : ∀ b, LP b = LP' b) (hAP : ∀ c, AP c = AP' c)
    (core : ∀ y, LP' (HI' (AD' y)) = AP' (LP' (HI' y))) (y : α) : LP (HI (AD y)) = AP (LP (HI y)) := by
  rw [hAD, hHI, hHI, hLP, hLP, hAP]
  exact core y

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArHT =====
section

/-!
# S4-EtArith-A, part P5e (step E1a): `hcTr` against `trE`

**`hcTr_eq_trE`**: `hcTr d Λ G n x = Hmap Λ (cut comparison) n (trE d (cut Λ Set.univ G) n x)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section T

variable {A B C D : Type*} {_ : Add A} {_ : Add B} {_ : Add C} {_ : Add D}

/-- Two `≃+` composites with the same first factor (generic, so the kernel compares at regular heads). -/
theorem trGen (E : A ≃+ B) (I1 : B ≃+ D) (I2 : B ≃+ C) (M : C → D) (h : ∀ b, I1 b = M (I2 b)) (x : A) :
    (E.trans I1) x = M ((E.trans I2) x) := h (E x)

end T

section ArHT

end ArHT

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArHL =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5): the one-row compact Leray isomorphism commutes with Frobenius

* `symmConj` (generic): conjugating an intertwining equation by `Hp.symm`;
* **`hcLerayEquiv_arithHc`**: for σ-data `d0 : CptIso c0 c0`, `dd : CptIso d d` over a common `σ_S`,
  `dbc = cptIsoBC d0 dd.eX hg`, `dP = cptIsoProd d0 dd hB` and a Weil sheaf `W` on `X0 ×_S Y`,
  `hcLerayEquiv (arithHc dd (rshriekW dbc i W) m x) = arithHc dP W (m + i) (hcLerayEquiv x)`;
* `hcLerayEquiv_frobHc` (geometric Frobenius `frobHc = arithHc⁻¹`) is in `Def_RP_EtArith_A_ArHF`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section SC

variable {D E : Type*} {_ : Add D} {_ : Add E}

/-- Conjugating an intertwining equation by `Hp.symm` (generic). -/
theorem symmConj (Hp : E ≃+ D) (arP : E ≃+ E) (aeP : D ≃+ D) (h2 : ∀ z, Hp (arP z) = aeP (Hp z)) (z : D) :
    Hp.symm (aeP z) = arP (Hp.symm z) := by
  apply Hp.injective
  rw [h2, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end SC

section ArHL

end ArHL

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArHF =====
section

/-!
# S4-EtArith-A, part P5-FROB (step E5e): the geometric Frobenius form

**`hcLerayEquiv_frobHc`**: the one-row compact Leray isomorphism commutes with `frobHc = arithHc⁻¹`
(from `hcLerayEquiv_arithHc`, file split for the 60 user-s rule).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section E5GenS

variable {A E : Type*} {_ : Add A} {_ : Add E}

theorem e5GenSymm (Φ : A ≃+ E) (arD : A ≃+ A) (arP : E ≃+ E) (h : ∀ x, Φ (arD x) = arP (Φ x)) (x : A) :
    Φ (arD.symm x) = arP.symm (Φ x) := by
  apply arP.injective
  rw [← h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end E5GenS

section ArHL

end ArHL

end RamanujanPetersson.EtArithA

end

end


