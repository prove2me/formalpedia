-- Prove2me | Definitions.hex_b5.hex_8c.Def_RPLib_FX_EtCupA_007
-- name    : RPLib_FX_EtCupA_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:29:30.265313+00:00
-- url     : https://prove2.me/theorems/b58cbb90-0397-5a1f-9ef2-0aa3a4f665ab
-- title:
--   The relative cup pairing of an open curve over a base, library file 007
-- statement:
--   File 007 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
--   * `S4.Def_RP_Degeneration_TrV`: S4-Degeneration, transport composition (FIB-BR T1): vertical pasting of base change cells
--   * `S4.Def_RP_EtCupA_LA`: S4-EtCup-A, STALK (K3): derived base change on cocycle classes, with any cochain lift
--   * `S4.Def_RP_EtCupA_LB`: S4-EtCup-A, STALK (K3): derived base change and the one-row isomorphism
--   * `S4.Def_RP_EtCupA_LC`: S4-EtCup-A, STALK (K3): derived base change and the one-row isomorphism (row `1`)
--   * `S4.Def_RP_EtCupA_Na`: S4-EtCup-A, STALK (N): naturality of the Leray row isomorphism `relRowIso`
--   * `S4.Def_RP_EtCupA_Nb`: S4-EtCup-A, STALK (N): the three squares of the naturality of `relLerayIso`
--   * `S4.Def_RP_EtCupA_MGa`: S4-EtCup-A, STALK (K3): base change of `relLerayIso`, abstract part
--   * `S4.Def_RP_EtCupA_MHa`: S4-EtCup-A, STALK (K3): base change of relative Leray for three commuting squares of schemes
--   * `S4.Def_RP_EtCupA_DiagZ`: S4-EtCup-A, STALK (D, Z-level, generic): the cube of extension-by-zero base changes
--   * `S4.Def_RP_EtCupA_Ta`: S4-EtCup-A, STALK (T): identity squares and sections of base changes
--   * `S4.Def_RP_EtCupA_Tc2`: S4-EtCup-A, STALK (T): **`openSq_bc`**: the forget map of `R^q f_!` commutes with `bcS`
--   * `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
--   * `S4.Def_RP_EtCupA_Td`: S4-EtCup-A, STALK (T): coherence of the pullbacks of the twists `Λ(n)`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_4c.hex_91.Def_RPLib_FX_EtArithA_006

/-!
# The relative cup pairing of an open curve over a base, library file 007

Declarations of the formalization of the cup product pairing
R^1 f_! F tensor R^1 f_! (F^dual) -> Lambda(-1) for f : U -> S, U open in A^1 x S (cupRel: Kuenneth
isomorphism, restriction to the diagonal, evaluation, trace), of its adjoint map (a4map), of the absolute
pairing on the affine line (cupAbs) and of the compatibility of all the pieces with base change to a
rational point of S (cupRel_stalk_lisse),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth and Frobenius structure libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_Degen_* and
RPLib_FX_FourB_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
* `S4.Def_RP_Degeneration_TrV`: S4-Degeneration, transport composition (FIB-BR T1): vertical pasting of base change cells
* `S4.Def_RP_EtCupA_LA`: S4-EtCup-A, STALK (K3): derived base change on cocycle classes, with any cochain lift
* `S4.Def_RP_EtCupA_LB`: S4-EtCup-A, STALK (K3): derived base change and the one-row isomorphism
* `S4.Def_RP_EtCupA_LC`: S4-EtCup-A, STALK (K3): derived base change and the one-row isomorphism (row `1`)
* `S4.Def_RP_EtCupA_Na`: S4-EtCup-A, STALK (N): naturality of the Leray row isomorphism `relRowIso`
* `S4.Def_RP_EtCupA_Nb`: S4-EtCup-A, STALK (N): the three squares of the naturality of `relLerayIso`
* `S4.Def_RP_EtCupA_MGa`: S4-EtCup-A, STALK (K3): base change of `relLerayIso`, abstract part
* `S4.Def_RP_EtCupA_MHa`: S4-EtCup-A, STALK (K3): base change of relative Leray for three commuting squares of schemes
* `S4.Def_RP_EtCupA_DiagZ`: S4-EtCup-A, STALK (D, Z-level, generic): the cube of extension-by-zero base changes
* `S4.Def_RP_EtCupA_Ta`: S4-EtCup-A, STALK (T): identity squares and sections of base changes
* `S4.Def_RP_EtCupA_Tc2`: S4-EtCup-A, STALK (T): **`openSq_bc`**: the forget map of `R^q f_!` commutes with `bcS`
* `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
* `S4.Def_RP_EtCupA_Td`: S4-EtCup-A, STALK (T): coherence of the pullbacks of the twists `Λ(n)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2T_Assoc =====
section

/-!
# S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`

For `g : A ⟶ B`, `f : B ⟶ C`, `e : C ⟶ D` and flexible composites `gf`, `fe`, `gfe`:
* **`etPullCompHom'_assoc`**: the site identity (maps into the triple pullback `g⁻¹ f⁻¹ e⁻¹ V`);
* **`pullCompIso'_assoc`**: `gfe^* Q ⟶ g^* fe^* Q ⟶ g^* f^* e^* Q` equals `gfe^* Q ⟶ gf^* e^* Q ⟶ g^* f^* e^* Q`
  (germ chase on the sections `pbSec`, `pull_hom_ext`); **`pullCompIso'_assoc_inv`**: the same for the inverses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (e : C ⟶ D)
  (gf : A ⟶ C) (fe : B ⟶ D) (gfe : A ⟶ D) (h1 : gfe = g ≫ fe) (h2 : fe = f ≫ e) (h3 : gfe = gf ≫ e)
  (h4 : gf = g ≫ f)

/-- `pullCompIso` is `pullCompIso'` along the literal composite. -/
theorem pullCompIso_eq' {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    pullCompIso Λ a b = pullCompIso' Λ a b (a ≫ b) rfl := by
  ext Q
  simp [pullCompIso', pullCongr]

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_Degeneration_TrV =====
section

/-!
# S4-Degeneration, transport composition (FIB-BR T1): vertical pasting of base change cells

`sqQ_hom_app'` (the pull-square iso through any diagonal `t`), **`sqQ_pasteV`** (pull squares paste along the
pull direction, from `pullCompIso'_assoc`) and **`bcCell_pasteV`**: base change cells paste along the pull
direction (counit characterisation of the mate). All schemes and maps are variables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithB2T

universe u

variable {Λ : Type u} [CommRing Λ]

theorem sqQ_eq_iso {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) :
    Mate.sqQ (Λ := Λ) ιX ιY h h' w =
      (pullCompIso' Λ h' ιY (h' ≫ ιY) rfl).symm ≪≫ pullCompIso' Λ ιX h (h' ≫ ιY) w := by
  rw [← pullCompIso_eq']
  rfl

theorem sqQ_hom_app' {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) (Q : EtSh Λ Y) :
    (Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app Q =
      (pullCompIso' Λ h' ιY (h' ≫ ιY) rfl).inv.app Q ≫ (pullCompIso' Λ ιX h (h' ≫ ιY) w).hom.app Q := by
  rw [sqQ_eq_iso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]

section PasteV

end PasteV

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtCupA_LA =====
section

/-!
# S4-EtCup-A, STALK (K3): derived base change on cocycle classes, with any cochain lift

* `cls P R q k`: the class in `R^(q+1) N` of a cocycle `k : Y ⟶ R(P^(q+1))`;
* `bcF β q φ : Ld(R^q N) ⟶ R'^q N'`: `bcMorGen` followed by `R'^q φ`, for `φ : Lc N ⟶ N'`;
* **`bcF_cls`** (KEY): `bcF` on classes, through ANY cochain map `Φ : Lc I ⟶ J` over `φ`;

-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

section Cls

variable {C : Type*} [Category C] [Abelian C] [HasInjectiveResolutions C] {D : Type*} [Category D] [Abelian D]
  (R : C ⥤ D) [R.Additive] {N : C} (P : InjectiveResolution N)

/-- **The class of a cocycle** `k : Y ⟶ R(P^(q+1))` in `R^(q+1) N`. -/
def cls (q : ℕ) {Y : D} (k : Y ⟶ R.obj (P.cocomplex.X (q + 1)))
    (hk : k ≫ R.map (P.cocomplex.d (q + 1) (q + 1 + 1)) = 0) : Y ⟶ (R.rightDerived (q + 1)).obj N :=
  ((R.mapHomologicalComplex _).obj P.cocomplex).liftCycles k (q + 1 + 1) (CochainComplex.next ℕ (q + 1)) hk ≫
    ((R.mapHomologicalComplex _).obj P.cocomplex).homologyπ (q + 1) ≫ (P.isoRightDerivedObj R (q + 1)).inv

theorem cls_congr (q : ℕ) {Y : D} {k k' : Y ⟶ R.obj (P.cocomplex.X (q + 1))} (h : k = k')
    (hk : k ≫ R.map (P.cocomplex.d (q + 1) (q + 1 + 1)) = 0)
    (hk' : k' ≫ R.map (P.cocomplex.d (q + 1) (q + 1 + 1)) = 0) : cls R P q k hk = cls R P q k' hk' := by
  subst h; rfl

theorem comp_cls (q : ℕ) {A Y : D} (a : A ⟶ Y) (k : Y ⟶ R.obj (P.cocomplex.X (q + 1)))
    (hk : k ≫ R.map (P.cocomplex.d (q + 1) (q + 1 + 1)) = 0)
    (hak : (a ≫ k) ≫ R.map (P.cocomplex.d (q + 1) (q + 1 + 1)) = 0) :
    a ≫ cls R P q k hk = cls R P q (a ≫ k) hak := by
  rw [cls, cls, ← Category.assoc, HomologicalComplex.comp_liftCycles]

/-- The universal class: `k = iCycles`. -/
theorem exists_epi_cls (q : ℕ) : ∃ (Y : D) (k : Y ⟶ R.obj (P.cocomplex.X (q + 1)))
    (hk : k ≫ R.map (P.cocomplex.d (q + 1) (q + 1 + 1)) = 0), Epi (cls R P q k hk) := by
  refine ⟨((R.mapHomologicalComplex _).obj P.cocomplex).cycles (q + 1),
    ((R.mapHomologicalComplex _).obj P.cocomplex).iCycles (q + 1),
    ((R.mapHomologicalComplex _).obj P.cocomplex).iCycles_d (q + 1) (q + 1 + 1), ?_⟩
  have h : ((R.mapHomologicalComplex _).obj P.cocomplex).liftCycles
      (((R.mapHomologicalComplex _).obj P.cocomplex).iCycles (q + 1)) (q + 1 + 1) (CochainComplex.next ℕ (q + 1))
      (((R.mapHomologicalComplex _).obj P.cocomplex).iCycles_d (q + 1) (q + 1 + 1)) = 𝟙 _ := by
    rw [← cancel_mono (((R.mapHomologicalComplex _).obj P.cocomplex).iCycles (q + 1)),
      HomologicalComplex.liftCycles_i, Category.id_comp]
  change Epi (((R.mapHomologicalComplex _).obj P.cocomplex).liftCycles
    (((R.mapHomologicalComplex _).obj P.cocomplex).iCycles (q + 1)) (q + 1 + 1) (CochainComplex.next ℕ (q + 1))
      (((R.mapHomologicalComplex _).obj P.cocomplex).iCycles_d (q + 1) (q + 1 + 1)) ≫ _)
  rw [h, Category.id_comp]
  infer_instance

end Cls

section Key

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {C' : Type*} [Category C'] [Abelian C'] {D' : Type*} [Category D'] [Abelian D']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology]
  (β : R ⋙ Ld ⟶ Lc ⋙ R') [HasInjectiveResolutions C] [HasInjectiveResolutions C']

/-- **The derived base change morphism with coefficients `φ : Lc N ⟶ N'`.** -/
def bcF (q : ℕ) {N : C} {N' : C'} (φ : Lc.obj N ⟶ N') :
    Ld.obj ((R.rightDerived q).obj N) ⟶ (R'.rightDerived q).obj N' :=
  bcMorGen R R' Lc Ld β q N ≫ (R'.rightDerived q).map φ

variable {N : C} {N' : C'} (φ : Lc.obj N ⟶ N') (I : InjectiveResolution N) (J : InjectiveResolution N')
  (Φ : (Lc.mapHomologicalComplex _).obj I.cocomplex ⟶ J.cocomplex)
  (hΦ : Lc.map (I.ι.f 0) ≫ Φ.f 0 = φ ≫ J.ι.f 0)

include hΦ in
/-- `bcF` through any cochain lift `Φ` of `φ`. -/
theorem bcF_eq (q : ℕ) : bcF R R' Lc Ld β q φ =
    Ld.map (I.isoRightDerivedObj R q).hom ≫
      (EtLeray.homologyMapIso Ld ((R.mapHomologicalComplex _).obj I.cocomplex) q).inv ≫
      HomologicalComplex.homologyMap
        (betaCx R R' Lc Ld β I.cocomplex ≫ (R'.mapHomologicalComplex _).map Φ) q ≫
      (J.isoRightDerivedObj R' q).inv := by
  let J₁ := injectiveResolution (Lc.obj N)
  have hom : Homotopy (liftLc Lc I J₁ ≫ InjectiveResolution.desc φ J J₁) Φ :=
    descRHomotopy (E := (ExRes.ofInj I).map Lc) _ _ (by
      change Lc.map (I.ι.f 0) ≫ ((liftLc Lc I J₁).f 0 ≫ (InjectiveResolution.desc φ J J₁).f 0) =
        Lc.map (I.ι.f 0) ≫ Φ.f 0
      rw [liftLc_f_zero_assoc, InjectiveResolution.desc_commutes_zero, hΦ])
  have key : HomologicalComplex.homologyMap ((betaCx R R' Lc Ld β I.cocomplex ≫
        (R'.mapHomologicalComplex _).map (liftLc Lc I J₁)) ≫
          (R'.mapHomologicalComplex _).map (InjectiveResolution.desc φ J J₁)) q =
      HomologicalComplex.homologyMap (betaCx R R' Lc Ld β I.cocomplex ≫ (R'.mapHomologicalComplex _).map Φ) q := by
    rw [Category.assoc, ← Functor.map_comp]
    exact ((R'.mapHomotopy hom).compLeft _).homologyMap_eq q
  rw [bcF, bcMorGen_eq R R' Lc Ld β q I J₁, R'.rightDerived_map_eq q φ (InjectiveResolution.desc φ J J₁)
      (InjectiveResolution.desc_commutes φ J J₁)]
  simp only [bcMorRes, Category.assoc, Iso.inv_hom_id_assoc, Functor.comp_map,
    HomologicalComplex.homologyFunctor_map]
  rw [← HomologicalComplex.homologyMap_comp_assoc, key]

include hΦ in
/-- **KEY: the derived base change morphism on cocycle classes**, through any cochain lift `Φ` of `φ`. -/
theorem bcF_cls (q : ℕ) {Y : D} (k : Y ⟶ R.obj (I.cocomplex.X (q + 1)))
    (hk : k ≫ R.map (I.cocomplex.d (q + 1) (q + 1 + 1)) = 0)
    (hk' : (Ld.map k ≫ β.app (I.cocomplex.X (q + 1)) ≫ R'.map (Φ.f (q + 1))) ≫
      R'.map (J.cocomplex.d (q + 1) (q + 1 + 1)) = 0) :
    Ld.map (cls R I q k hk) ≫ bcF R R' Lc Ld β (q + 1) φ =
      cls R' J q (Ld.map k ≫ β.app (I.cocomplex.X (q + 1)) ≫ R'.map (Φ.f (q + 1))) hk' := by
  have hk0 : Ld.map k ≫ ((Ld.mapHomologicalComplex _).obj ((R.mapHomologicalComplex _).obj I.cocomplex)).d
      (q + 1) (q + 1 + 1) = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp, hk,
      Functor.map_zero]
  have e1 := map_liftCycles_homologyπ_cx Ld ((R.mapHomologicalComplex _).obj I.cocomplex) (q + 1) (q + 1 + 1)
    (CochainComplex.next ℕ (q + 1)) k hk hk0
  have hψ : Ld.map k ≫ (betaCx R R' Lc Ld β I.cocomplex ≫ (R'.mapHomologicalComplex _).map Φ).f (q + 1) =
      Ld.map k ≫ β.app (I.cocomplex.X (q + 1)) ≫ R'.map (Φ.f (q + 1)) := by
    rw [HomologicalComplex.comp_f, betaCx_f, Functor.mapHomologicalComplex_map_f]
  have e2 := liftCycles_homologyπ_homologyMap (betaCx R R' Lc Ld β I.cocomplex ≫
      (R'.mapHomologicalComplex _).map Φ) (q + 1) (q + 1 + 1) (CochainComplex.next ℕ (q + 1))
    (Ld.map k) hk0 (hψ ▸ hk')
  rw [bcF_eq R R' Lc Ld β φ I J Φ hΦ (q + 1), cls, cls]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Ld.map_comp_assoc (I.isoRightDerivedObj R (q + 1)).inv, Iso.inv_hom_id, Ld.map_id, Category.id_comp,
    ← Ld.map_comp_assoc, reassoc_of% e1, reassoc_of% e2]
  exact congrArg (fun t => t ≫ ((R'.mapHomologicalComplex _).obj J.cocomplex).homologyπ (q + 1) ≫
    (J.isoRightDerivedObj R' (q + 1)).inv) (EtCompact.liftCycles_eq_of_eq _ _ _ _ hψ _ _)

end Key

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_LB =====
section

/-!
# S4-EtCup-A, STALK (K3): derived base change and the one-row isomorphism

* `bcF_dsIso`: `bcF` commutes with the dimension shift `dsIso`;
* `bcF_dl`: `bcF` in degree `1` and `dl : R(Qc P) ⟶ R¹ N`;
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

section Nat

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {C' : Type*} [Category C'] [Abelian C'] {D' : Type*} [Category D'] [Abelian D']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology]
  (β : R ⋙ Ld ⟶ Lc ⋙ R') [HasInjectiveResolutions C] [HasInjectiveResolutions C']

theorem bcF_left (q : ℕ) {N N₁ : C} {N' : C'} (u : N ⟶ N₁) (v : Lc.obj N₁ ⟶ N') :
    Ld.map ((R.rightDerived q).map u) ≫ bcF R R' Lc Ld β q v = bcF R R' Lc Ld β q (Lc.map u ≫ v) := by
  rw [bcF, bcF, ← Category.assoc, bcMorGen_natural, Functor.map_comp, Category.assoc]

theorem bcF_right (q : ℕ) {N : C} {N' N₁' : C'} (v : Lc.obj N ⟶ N') (w : N' ⟶ N₁') :
    bcF R R' Lc Ld β q (v ≫ w) = bcF R R' Lc Ld β q v ≫ (R'.rightDerived q).map w := by
  rw [bcF, bcF, Functor.map_comp, Category.assoc]

end Nat

section Ds

variable {C : Type*} [Category C] [Abelian C] [HasInjectiveResolutions C] {D : Type*} [Category D] [Abelian D]
  (R : C ⥤ D) [R.Additive] {N : C} (P : InjectiveResolution N)

theorem cls_sh_cocycle {q : ℕ} {Y : D} {k : Y ⟶ R.obj (P.cocomplex.X (q + 2))}
    (hk1 : k ≫ R.map ((shRes P).cocomplex.d (q + 1) (q + 1 + 1)) = 0) :
    k ≫ R.map (P.cocomplex.d (q + 2) (q + 2 + 1)) = 0 :=
  (congrArg (fun t => k ≫ R.map t) (shCx_d' P q).symm).trans hk1

/-- `dsIso` on classes. -/
theorem cls_dsIso (q : ℕ) {Y : D} (k : Y ⟶ R.obj (P.cocomplex.X (q + 2)))
    (hk1 : k ≫ R.map ((shRes P).cocomplex.d (q + 1) (q + 1 + 1)) = 0) :
    cls R (shRes P) q k hk1 ≫ (dsIso P R q).hom = cls R P (q + 1) k (cls_sh_cocycle R P hk1) := by
  rw [cls, cls, Category.assoc, Category.assoc]
  exact dsIso_cls P R q k (cls_sh_cocycle R P hk1) hk1

theorem dQ_cocycle : R.map (dQ P) ≫ R.map (P.cocomplex.d (0 + 1) (0 + 1 + 1)) = 0 := by
  rw [← R.map_comp, dQ_d12, R.map_zero]

/-- The connecting map `R(Qc P) ⟶ R¹ N`. -/
def dl [PreservesFiniteLimits R] : R.obj (Qc P) ⟶ (R.rightDerived 1).obj N :=
  cokernel.π (Rπ P R) ≫ (r1Iso P R).inv

theorem dl_eq [PreservesFiniteLimits R] : dl R P = cls R P 0 (R.map (dQ P)) (dQ_cocycle R P) := by
  rw [dl, Iso.comp_inv_eq, cls, Category.assoc, Category.assoc]
  exact (r1Iso_cls P R (dQ_cocycle R P)).symm

end Ds

section Sh

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {C' : Type*} [Category C'] [Abelian C'] {D' : Type*} [Category D'] [Abelian D']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms] [Lc.PreservesEpimorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology] [Ld.PreservesEpimorphisms]
  (β : R ⋙ Ld ⟶ Lc ⋙ R') [HasInjectiveResolutions C] [HasInjectiveResolutions C']
  {N : C} {N' : C'} (φ : Lc.obj N ⟶ N') (P : InjectiveResolution N) (P' : InjectiveResolution N')
  (Φ : (Lc.mapHomologicalComplex _).obj P.cocomplex ⟶ P'.cocomplex)
  (hΦ : Lc.map (P.ι.f 0) ≫ Φ.f 0 = φ ≫ P'.ι.f 0)
  (ψ : Lc.obj (Qc P) ⟶ Qc P')
  (hψ : Lc.map (cokernel.π (P.ι.f 0)) ≫ ψ = Φ.f 0 ≫ cokernel.π (P'.ι.f 0))

omit [Lc.PreservesHomology] [Lc.PreservesMonomorphisms] in
include hψ in
theorem dQ_Φ : Lc.map (dQ P) ≫ Φ.f 1 = ψ ≫ dQ P' := by
  rw [← cancel_epi (Lc.map (cokernel.π (P.ι.f 0))), ← Lc.map_comp_assoc, π_dQ, reassoc_of% hψ, π_dQ]
  exact (Φ.comm 0 1).symm

/-- `Φ` shifted. -/
def shΦ : (Lc.mapHomologicalComplex _).obj (shRes P).cocomplex ⟶ (shRes P').cocomplex where
  f n := Φ.f (n + 1)
  comm' := by
    rintro i _ rfl
    change Φ.f (i + 1) ≫ (shCx P').d i (i + 1) = Lc.map ((shCx P).d i (i + 1)) ≫ Φ.f (i + 2)
    rw [shCx_d, shCx_d]
    exact Φ.comm (i + 1) (i + 2)

include hψ in
theorem shΦ_zero : Lc.map ((shRes P).ι.f 0) ≫ (shΦ Lc P P' Φ).f 0 = ψ ≫ (shRes P').ι.f 0 := by
  have e : (shRes P).ι.f 0 = dQ P := ι_f0 P
  have e' : (shRes P').ι.f 0 = dQ P' := ι_f0 P'
  rw [e, e']
  exact dQ_Φ Lc P P' Φ ψ hψ

include hΦ hψ in
/-- **`bcF` commutes with the dimension shift.** -/
theorem bcF_dsIso (q : ℕ) :
    Ld.map (dsIso P R q).hom ≫ bcF R R' Lc Ld β (q + 2) φ =
      bcF R R' Lc Ld β (q + 1) ψ ≫ (dsIso P' R' q).hom := by
  obtain ⟨Y, k, hk, hepi⟩ := exists_epi_cls R (shRes P) q
  have := Ld.map_epi (cls R (shRes P) q k hk)
  have hk' : (Ld.map k ≫ β.app ((shRes P).cocomplex.X (q + 1)) ≫ R'.map ((shΦ Lc P P' Φ).f (q + 1))) ≫
      R'.map ((shRes P').cocomplex.d (q + 1) (q + 1 + 1)) = 0 := by
    have h1 := (shΦ Lc P P' Φ).comm (q + 1) (q + 1 + 1)
    have h2 := β.naturality ((shRes P).cocomplex.d (q + 1) (q + 1 + 1))
    simp only [Category.assoc, ← R'.map_comp, h1]
    rw [R'.map_comp]
    change Ld.map k ≫ β.app _ ≫ R'.map (Lc.map _) ≫ _ = 0
    rw [← reassoc_of% h2]
    change Ld.map k ≫ Ld.map (R.map _) ≫ _ = 0
    rw [← Ld.map_comp_assoc, hk, Ld.map_zero, zero_comp]
  rw [← cancel_epi (Ld.map (cls R (shRes P) q k hk)), ← Ld.map_comp_assoc, cls_dsIso, ← Category.assoc,
    bcF_cls R R' Lc Ld β ψ (shRes P) (shRes P') (shΦ Lc P P' Φ) (shΦ_zero Lc P P' Φ ψ hψ) q k hk hk', cls_dsIso]
  exact bcF_cls R R' Lc Ld β φ P P' Φ hΦ (q + 1) k _ _

include hΦ hψ in
/-- **`bcF` in degree `1` and the connecting map.** -/
theorem bcF_dl [PreservesFiniteLimits R] [PreservesFiniteLimits R'] :
    Ld.map (dl R P) ≫ bcF R R' Lc Ld β 1 φ = (β.app (Qc P) ≫ R'.map ψ) ≫ dl R' P' := by
  have e : Ld.map (R.map (dQ P)) ≫ β.app (P.cocomplex.X (0 + 1)) ≫ R'.map (Φ.f (0 + 1)) =
      (β.app (Qc P) ≫ R'.map ψ) ≫ R'.map (dQ P') := by
    have h2 := β.naturality (dQ P)
    have h3 := dQ_Φ Lc P P' Φ ψ hψ
    rw [Category.assoc, ← R'.map_comp, ← h3, R'.map_comp]
    exact (reassoc_of% h2) (R'.map (Φ.f 1))
  have hk' : ((β.app (Qc P) ≫ R'.map ψ) ≫ R'.map (dQ P')) ≫ R'.map (P'.cocomplex.d (0 + 1) (0 + 1 + 1)) = 0 := by
    rw [Category.assoc, dQ_cocycle, comp_zero]
  rw [dl_eq, dl_eq, comp_cls R' P' 0 _ _ (dQ_cocycle R' P') hk']
  exact (bcF_cls R R' Lc Ld β φ P P' Φ hΦ 0 (R.map (dQ P)) (dQ_cocycle R P) (by rw [e]; exact hk')).trans
    (cls_congr R' P' 0 e _ _)

include hΦ in
/-- The map `ψ` exists. -/
theorem exists_ψ : ∃ ψ : Lc.obj (Qc P) ⟶ Qc P',
    Lc.map (cokernel.π (P.ι.f 0)) ≫ ψ = Φ.f 0 ≫ cokernel.π (P'.ι.f 0) := by
  have hex : ((presQ P).map Lc).Exact := (presQ_shortExact P).exact.map Lc
  have : Epi ((presQ P).map Lc).g := Lc.map_epi (cokernel.π (P.ι.f 0))
  have h0 : ((presQ P).map Lc).f ≫ (Φ.f 0 ≫ cokernel.π (P'.ι.f 0)) = 0 := by
    change Lc.map (P.ι.f 0) ≫ Φ.f 0 ≫ cokernel.π (P'.ι.f 0) = 0
    rw [reassoc_of% hΦ, cokernel.condition, comp_zero]
  exact ⟨hex.desc _ h0, hex.g_desc _ h0⟩

end Sh

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_LC =====
section

/-!
# S4-EtCup-A, STALK (K3): derived base change and the one-row isomorphism (row `1`)

* `cls_acyc`, `bcF_acyc`: `bcF` commutes with `acycIso`;
* **`row1Iso_bc`**, **`relRowIso_bc`**: `bcF` commutes with the one-row isomorphism for the row `1`, degrees `m + 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

theorem zero_alg {A : Type*} [Category A] [Preadditive A] {X0 X1 X2 X3 X4 Y2 : A} (k : X0 ⟶ X1) (b : X1 ⟶ X2)
    (m : X2 ⟶ X3) (n : X3 ⟶ X4) (d : X1 ⟶ Y2) (b' : Y2 ⟶ X3) (h : b ≫ m = d ≫ b') (hz : k ≫ d = 0) :
    k ≫ b ≫ m ≫ n = 0 := by
  rw [reassoc_of% h, reassoc_of% hz, zero_comp]

section Acyc

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D] {E : Type*} [Category E]
  [Abelian E] [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (F1 : C ⥤ D) [F1.Additive] [PreservesFiniteLimits F1] [F1.PreservesInjectiveObjects]
  (F2 : D ⥤ E) [F2.Additive] [PreservesFiniteLimits F2]

/-- `acycIso` on classes. -/
theorem cls_acyc (Q : C) (hQ : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 1)).obj Q)) (q : ℕ) {Y : E}
    (k : Y ⟶ F2.obj (F1.obj ((injectiveResolution Q).cocomplex.X (q + 1))))
    (hk : k ≫ (F1 ⋙ F2).map ((injectiveResolution Q).cocomplex.d (q + 1) (q + 1 + 1)) = 0)
    (hk' : k ≫ F2.map ((mapRes F1 (injectiveResolution Q) hQ).cocomplex.d (q + 1) (q + 1 + 1)) = 0) :
    cls (F1 ⋙ F2) (injectiveResolution Q) q k hk ≫ (acycIso F1 F2 Q hQ (q + 1)).hom =
      cls F2 (mapRes F1 (injectiveResolution Q) hQ) q k hk' := by
  let θ := ((Functor.mapHomologicalComplexCompIso (Iso.refl (F1 ⋙ F2)) (ComplexShape.up ℕ)).app
    (injectiveResolution Q).cocomplex).inv
  have hθ : k ≫ θ.f (q + 1) = k := Category.comp_id _
  have e := liftCycles_homologyπ_homologyMap θ (q + 1) (q + 1 + 1) (CochainComplex.next ℕ (q + 1)) k hk
    (by rw [hθ]; exact hk')
  rw [cls, cls, acycIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  refine ((reassoc_of% e) (((mapRes F1 (injectiveResolution Q) hQ).isoRightDerivedObj F2 (q + 1)).inv)).trans ?_
  exact congrArg (fun t => t ≫ ((F2.mapHomologicalComplex _).obj
    (mapRes F1 (injectiveResolution Q) hQ).cocomplex).homologyπ (q + 1) ≫
    ((mapRes F1 (injectiveResolution Q) hQ).isoRightDerivedObj F2 (q + 1)).inv)
    (EtCompact.liftCycles_eq_of_eq _ _ _ _ hθ _ _)

end Acyc

section Bc

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D] {E : Type*} [Category E]
  [Abelian E] {C' : Type*} [Category C'] [Abelian C'] {D' : Type*} [Category D'] [Abelian D'] {E' : Type*}
  [Category E'] [Abelian E'] [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  [HasInjectiveResolutions C'] [HasInjectiveResolutions D']
  (F1 : C ⥤ D) [F1.Additive] [PreservesFiniteLimits F1] [F1.PreservesInjectiveObjects]
  (F2 : D ⥤ E) [F2.Additive] [PreservesFiniteLimits F2]
  (F1' : C' ⥤ D') [F1'.Additive] [PreservesFiniteLimits F1'] [F1'.PreservesInjectiveObjects]
  (F2' : D' ⥤ E') [F2'.Additive] [PreservesFiniteLimits F2']
  (eC : C ⥤ C') [eC.Additive] [eC.PreservesHomology] [eC.PreservesMonomorphisms] [eC.PreservesEpimorphisms]
  (eD : D ⥤ D') [eD.Additive] [eD.PreservesHomology] [eD.PreservesMonomorphisms] [eD.PreservesEpimorphisms]
  (eE : E ⥤ E') [eE.Additive] [eE.PreservesHomology] [eE.PreservesEpimorphisms]
  (β1 : F1 ⋙ eD ⟶ eC ⋙ F1') (β2 : F2 ⋙ eE ⟶ eD ⋙ F2')
  (β12 : (F1 ⋙ F2) ⋙ eE ⟶ eC ⋙ F1' ⋙ F2')
  (h12 : ∀ X, β12.app X = β2.app (F1.obj X) ≫ F2'.map (β1.app X))

include h12 in
/-- **`bcF` commutes with `acycIso`.** -/
theorem bcF_acyc {Q : C} {Q' : C'} (hQ : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 1)).obj Q))
    (hQ' : ∀ q : ℕ, IsZero ((F1'.rightDerived (q + 1)).obj Q')) (ψ : eC.obj Q ⟶ Q') (q : ℕ) :
    eE.map (acycIso F1 F2 Q hQ (q + 1)).hom ≫ bcF F2 F2' eD eE β2 (q + 1) (β1.app Q ≫ F1'.map ψ) =
      bcF (F1 ⋙ F2) (F1' ⋙ F2') eC eE β12 (q + 1) ψ ≫ (acycIso F1' F2' Q' hQ' (q + 1)).hom := by
  let I := injectiveResolution Q
  let I' := injectiveResolution Q'
  let Φ : (eC.mapHomologicalComplex _).obj I.cocomplex ⟶ I'.cocomplex := descR ψ ((ExRes.ofInj I).map eC) I'
  have hΦ : eC.map (I.ι.f 0) ≫ Φ.f 0 = ψ ≫ I'.ι.f 0 := descR_f_zero ψ ((ExRes.ofInj I).map eC) I'
  let Φ2 : (eD.mapHomologicalComplex _).obj (mapRes F1 I hQ).cocomplex ⟶ (mapRes F1' I' hQ').cocomplex :=
    betaCx F1 F1' eC eD β1 I.cocomplex ≫ (F1'.mapHomologicalComplex _).map Φ
  have hΦ2 : eD.map ((mapRes F1 I hQ).ι.f 0) ≫ Φ2.f 0 = (β1.app Q ≫ F1'.map ψ) ≫ (mapRes F1' I' hQ').ι.f 0 := by
    have e1 : (mapRes F1 I hQ).ι.f 0 = F1.map (I.ι.f 0) := mapRes_ι_f0 F1 I
    have e2 : (mapRes F1' I' hQ').ι.f 0 = F1'.map (I'.ι.f 0) := mapRes_ι_f0 F1' I'
    have h1 := β1.naturality (I.ι.f 0)
    rw [e1, e2, Category.assoc, ← F1'.map_comp, ← hΦ, F1'.map_comp]
    exact (reassoc_of% h1) (F1'.map (Φ.f 0))
  obtain ⟨Y, k, hk, hepi⟩ := exists_epi_cls (F1 ⋙ F2) I q
  have := eE.map_epi (cls (F1 ⋙ F2) I q k hk)
  have e : eE.map k ≫ β12.app (I.cocomplex.X (q + 1)) ≫ (F1' ⋙ F2').map (Φ.f (q + 1)) =
      eE.map k ≫ β2.app ((mapRes F1 I hQ).cocomplex.X (q + 1)) ≫ F2'.map (Φ2.f (q + 1)) := by
    rw [h12]
    change _ ≫ (_ ≫ _) ≫ F2'.map (F1'.map (Φ.f (q + 1))) = _ ≫ _ ≫ F2'.map (β1.app _ ≫ F1'.map (Φ.f (q + 1)))
    rw [Functor.map_comp, Category.assoc]
    rfl
  have hk' : (eE.map k ≫ β12.app (I.cocomplex.X (q + 1)) ≫ (F1' ⋙ F2').map (Φ.f (q + 1))) ≫
      (F1' ⋙ F2').map (I'.cocomplex.d (q + 1) (q + 1 + 1)) = 0 := by
    have h1 := Φ.comm (q + 1) (q + 1 + 1)
    have h2 := β12.naturality (I.cocomplex.d (q + 1) (q + 1 + 1))
    simp only [Category.assoc, ← Functor.map_comp, h1]
    rw [Functor.map_comp]
    change eE.map k ≫ β12.app _ ≫ (F1' ⋙ F2').map (eC.map _) ≫ _ = 0
    have h2' : β12.app (I.cocomplex.X (q + 1)) ≫ (F1' ⋙ F2').map (eC.map (I.cocomplex.d (q + 1) (q + 1 + 1))) =
        eE.map ((F1 ⋙ F2).map (I.cocomplex.d (q + 1) (q + 1 + 1))) ≫ β12.app (I.cocomplex.X (q + 1 + 1)) := h2.symm
    exact zero_alg _ _ _ _ _ _ h2' (by rw [← eE.map_comp, hk, eE.map_zero])
  rw [← cancel_epi (eE.map (cls (F1 ⋙ F2) I q k hk)), ← eE.map_comp_assoc, cls_acyc F1 F2 Q hQ q k hk hk,
    ← Category.assoc, bcF_cls (F1 ⋙ F2) (F1' ⋙ F2') eC eE β12 ψ I I' Φ hΦ q k hk hk',
    cls_acyc F1' F2' Q' hQ' q _ hk' hk']
  refine (bcF_cls F2 F2' eD eE β2 (β1.app Q ≫ F1'.map ψ) (mapRes F1 I hQ) (mapRes F1' I' hQ') Φ2 hΦ2 q k hk
    (by rw [← e]; exact hk')).trans ?_
  exact cls_congr _ _ _ e.symm _ _

theorem row1Iso_hom {N : C} (P : InjectiveResolution N) [Injective (F1.obj N)]
    (hN : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 2)).obj N)) (m : ℕ) :
    (row1Iso F1 F2 P hN (m + 1)).hom = (dsIso P (F1 ⋙ F2) m).inv ≫
      (acycIso F1 F2 (Qc P) (qc_acyc F1 P hN) (m + 1)).hom ≫ (F2.rightDerived (m + 1)).map (dl F1 P) := by
  rw [dl, Functor.map_comp]
  rfl

include h12 in
/-- **`bcF` commutes with the one-row isomorphism, row `1`.** -/
theorem row1Iso_bc {N : C} {N' : C'} (φ : eC.obj N ⟶ N') (P : InjectiveResolution N)
    (P' : InjectiveResolution N') [Injective (F1.obj N)] [Injective (F1'.obj N')]
    (hN : ∀ q : ℕ, IsZero ((F1.rightDerived (q + 2)).obj N))
    (hN' : ∀ q : ℕ, IsZero ((F1'.rightDerived (q + 2)).obj N')) (m : ℕ) :
    eE.map (row1Iso F1 F2 P hN (m + 1)).hom ≫
        bcF F2 F2' eD eE β2 (m + 1) (bcF F1 F1' eC eD β1 1 φ) =
      bcF (F1 ⋙ F2) (F1' ⋙ F2') eC eE β12 (m + 2) φ ≫ (row1Iso F1' F2' P' hN' (m + 1)).hom := by
  let Φ : (eC.mapHomologicalComplex _).obj P.cocomplex ⟶ P'.cocomplex := descR φ ((ExRes.ofInj P).map eC) P'
  have hΦ : eC.map (P.ι.f 0) ≫ Φ.f 0 = φ ≫ P'.ι.f 0 := descR_f_zero φ ((ExRes.ofInj P).map eC) P'
  obtain ⟨ψ, hψ⟩ := exists_ψ eC φ P P' Φ hΦ
  have a1 := bcF_dsIso (F1 ⋙ F2) (F1' ⋙ F2') eC eE β12 φ P P' Φ hΦ ψ hψ m
  have a2 := bcF_dl F1 F1' eC eD β1 φ P P' Φ hΦ ψ hψ
  have a3 := bcF_acyc F1 F2 F1' F2' eC eD eE β1 β2 β12 h12 (qc_acyc F1 P hN) (qc_acyc F1' P' hN') ψ m
  rw [← cancel_epi (eE.map (dsIso P (F1 ⋙ F2) m).hom), reassoc_of% a1, row1Iso_hom, row1Iso_hom,
    Iso.hom_inv_id_assoc, ← eE.map_comp_assoc, Iso.hom_inv_id_assoc, eE.map_comp, Category.assoc, bcF_left, a2,
    bcF_right, reassoc_of% a3]

include h12 in
/-- **`bcF` commutes with `relRowIso`, row `1`.** -/
theorem relRowIso_bc {N : C} {N' : C'} (φ : eC.obj N ⟶ N')
    (hN : ∀ q : ℕ, q ≠ 1 → IsZero ((F1.rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ 1 → IsZero ((F1'.rightDerived q).obj N')) (m : ℕ) :
    eE.map (relRowIso F1 F2 1 N hN (m + 1)).hom ≫
        bcF F2 F2' eD eE β2 (m + 1) (bcF F1 F1' eC eD β1 1 φ) =
      bcF (F1 ⋙ F2) (F1' ⋙ F2') eC eE β12 (m + 2) φ ≫ (relRowIso F1' F2' 1 N' hN' (m + 1)).hom := by
  have : Injective (F1.obj N) :=
    ((hN 0 (by omega)).of_iso (F1.rightDerivedZeroIsoSelf.app N).symm).injective
  have : Injective (F1'.obj N') :=
    ((hN' 0 (by omega)).of_iso (F1'.rightDerivedZeroIsoSelf.app N').symm).injective
  exact row1Iso_bc F1 F2 F1' F2' eC eD eE β1 β2 β12 h12 φ (injectiveResolution N) (injectiveResolution N')
    (fun q => hN (q + 2) (by omega)) (fun q => hN' (q + 2) (by omega)) m

end Bc

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Na =====
section

/-!
# S4-EtCup-A, STALK (N): naturality of the Leray row isomorphism `relRowIso`

* `bcF_id`: the base change morphism of derived functors along identities is functoriality;
* **`relRow_nat`**: `relRowIso F1 F2 1` is natural (positive degrees).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtLeray

section Id

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D] [HasInjectiveResolutions C]
  (R : C ⥤ D) [R.Additive]

/-- The identity cell `R ⋙ 𝟭 ⟶ 𝟭 ⋙ R`. -/
def idnCell : R ⋙ 𝟭 D ⟶ 𝟭 C ⋙ R where
  app X := 𝟙 (R.obj X)
  naturality X Y f := (Category.comp_id (R.map f)).trans (Category.id_comp (R.map f)).symm

theorem idnCell_app (X : C) : (idnCell R).app X = 𝟙 (R.obj X) := rfl

/-- The identity comparison `(𝟭 C) I ⟶ I` of an injective resolution. -/
def idnRes {N : C} (I : InjectiveResolution N) : ((𝟭 C).mapHomologicalComplex _).obj I.cocomplex ⟶ I.cocomplex where
  f i := 𝟙 (I.cocomplex.X i)
  comm' i j _ := (Category.id_comp _).trans (Category.comp_id _).symm

theorem idnRes_f {N : C} (I : InjectiveResolution N) (i : ℕ) : (idnRes I).f i = 𝟙 (I.cocomplex.X i) := rfl

theorem bcF_idn (β : R ⋙ 𝟭 D ⟶ 𝟭 C ⋙ R) (hβ : ∀ X, β.app X = 𝟙 (R.obj X)) (q : ℕ) (N : C) :
    bcF R R (𝟭 C) (𝟭 D) β (q + 1) (N := N) (N' := N) (𝟙 N) = 𝟙 ((R.rightDerived (q + 1)).obj N) := by
  let I := injectiveResolution N
  obtain ⟨Y, k, hk, he⟩ := exists_epi_cls R I q
  have hk2 : ((𝟭 D).map k ≫ β.app (I.cocomplex.X (q + 1)) ≫ R.map ((idnRes I).f (q + 1))) = k := by
    rw [hβ, idnRes_f, R.map_id]
    exact (congrArg (fun t => k ≫ t) (Category.id_comp _)).trans (Category.comp_id _)
  have h := bcF_cls R R (𝟭 C) (𝟭 D) β (N := N) (N' := N) (𝟙 N) I I (idnRes I)
    ((Category.comp_id _).trans (Category.id_comp _).symm) q k hk (by rw [hk2]; exact hk)
  have h2 : cls R I q k hk ≫ bcF R R (𝟭 C) (𝟭 D) β (q + 1) (N := N) (N' := N) (𝟙 N) = cls R I q k hk :=
    h.trans (cls_congr R I q hk2 _ _)
  exact (cancel_epi (cls R I q k hk)).1 (h2.trans (Category.comp_id _).symm)

/-- **The base change morphism along identities is functoriality.** -/
theorem bcF_id (β : R ⋙ 𝟭 D ⟶ 𝟭 C ⋙ R) (hβ : ∀ X, β.app X = 𝟙 (R.obj X)) (q : ℕ) {N N' : C} (φ : N ⟶ N') :
    bcF R R (𝟭 C) (𝟭 D) β (q + 1) (N := N) (N' := N') φ = (R.rightDerived (q + 1)).map φ := by
  have h := bcF_right R R (𝟭 C) (𝟭 D) β (q + 1) (N := N) (N' := N) (N₁' := N') (𝟙 N) φ
  have e : (𝟙 N : N ⟶ N) ≫ φ = φ := Category.id_comp φ
  have h' : bcF R R (𝟭 C) (𝟭 D) β (q + 1) (N := N) (N' := N') φ =
      bcF R R (𝟭 C) (𝟭 D) β (q + 1) (N := N) (N' := N) (𝟙 N) ≫ (R.rightDerived (q + 1)).map φ :=
    (congrArg (fun t => bcF R R (𝟭 C) (𝟭 D) β (q + 1) (N := N) (N' := N') t) e.symm).trans h
  rw [h', bcF_idn R β hβ q N]
  exact Category.id_comp _

end Id

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D] {E : Type*} [Category E]
  [Abelian E] [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (F1 : C ⥤ D) [F1.Additive] [PreservesFiniteLimits F1] [F1.PreservesInjectiveObjects]
  (F2 : D ⥤ E) [F2.Additive] [PreservesFiniteLimits F2]

/-- **`relRowIso` is natural.** -/
theorem relRow_nat {N N' : C} (φ : N ⟶ N') (hN : ∀ q : ℕ, q ≠ 1 → IsZero ((F1.rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ 1 → IsZero ((F1.rightDerived q).obj N')) (m : ℕ) :
    ((F1 ⋙ F2).rightDerived (m + 1 + 1)).map φ ≫ (relRowIso F1 F2 1 N' hN' (m + 1)).hom =
      (relRowIso F1 F2 1 N hN (m + 1)).hom ≫ (F2.rightDerived (m + 1)).map ((F1.rightDerived 1).map φ) := by
  have h := relRowIso_bc F1 F2 F1 F2 (𝟭 C) (𝟭 D) (𝟭 E) (idnCell F1) (idnCell F2) (idnCell (F1 ⋙ F2))
    (fun Q => ((Category.id_comp _).trans (F2.map_id _)).symm) (N := N) (N' := N') φ hN hN' m
  rw [bcF_id F1 (idnCell F1) (idnCell_app F1) 0 φ, bcF_id F2 (idnCell F2) (idnCell_app F2) m,
    bcF_id (F1 ⋙ F2) (idnCell (F1 ⋙ F2)) (idnCell_app _) (m + 1) φ] at h
  exact h.symm

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Nb =====
section

/-!
# S4-EtCup-A, STALK (N): the three squares of the naturality of `relLerayIso`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))

theorem relRowP_nat [PreservesFiniteLimits (push (prodPr c0 d) Λ)] [PreservesFiniteLimits (push d.fbar Λ)] [(push (prodPr c0 d) Λ).PreservesInjectiveObjects] {M M' : EtSh Λ (c0.prod d).P} (φ : M ⟶ M')
    (hN : ∀ q : ℕ, q ≠ 1 → IsZero (((push (prodPr c0 d) Λ).rightDerived q).obj M))
    (hN' : ∀ q : ℕ, q ≠ 1 → IsZero (((push (prodPr c0 d) Λ).rightDerived q).obj M')) (m : ℕ) :
    ((push (prodPr c0 d) Λ ⋙ push d.fbar Λ).rightDerived (m + 1 + 1)).map φ ≫ (relRowIso (push (prodPr c0 d) Λ) (push d.fbar Λ) 1 M' hN' (m + 1)).hom =
      (relRowIso (push (prodPr c0 d) Λ) (push d.fbar Λ) 1 M hN (m + 1)).hom ≫ ((push d.fbar Λ).rightDerived (m + 1)).map (((push (prodPr c0 d) Λ).rightDerived 1).map φ) :=
  relRow_nat (push (prodPr c0 d) Λ) (push d.fbar Λ) φ hN hN' m

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MGa =====
section

/-!
# S4-EtCup-A, STALK (K3): base change of `relLerayIso`, abstract part

* `bcMorGen_tail`: base change morphisms commute with the derived transformations of `α : G₂ ⟶ G`;
* **`relLeray_gen`**: the composite `R^(m+2) F ≅ R^(m+2)(F1 ⋙ F2) ≅ R^(m+1) F2 (R^1 F1) ≅ R^(m+1) F2 K`
  commutes with base change.
-/

set_option autoImplicit false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

section Tail

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {C' : Type*} [Category C'] [Abelian C'] {D' : Type*} [Category D'] [Abelian D']
  [HasInjectiveResolutions C] [HasInjectiveResolutions C']
  (G₂ G : C ⥤ D) [G₂.Additive] [G.Additive] (G₂' G' : C' ⥤ D') [G₂'.Additive] [G'.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology]
  (β₂ : G₂ ⋙ Ld ⟶ Lc ⋙ G₂') (β : G ⋙ Ld ⟶ Lc ⋙ G') (α : G₂ ⟶ G) (α' : G₂' ⟶ G')
  (h : ∀ X, Ld.map (α.app X) ≫ β.app X = β₂.app X ≫ α'.app (Lc.obj X))

include h in
set_option backward.isDefEq.respectTransparency false in
/-- Base change morphisms and derived natural transformations. -/
theorem bcMorGen_tail (q : ℕ) (X : C) :
    Ld.map ((NatTrans.rightDerived α q).app X) ≫ bcMorGen G G' Lc Ld β q X =
      bcMorGen G₂ G₂' Lc Ld β₂ q X ≫ (NatTrans.rightDerived α' q).app (Lc.obj X) := by
  have key : (Ld.mapHomologicalComplex _).map
        ((NatTrans.mapHomologicalComplex α _).app (injectiveResolution X).cocomplex) ≫
      betaCx G G' Lc Ld β (injectiveResolution X).cocomplex ≫
        (G'.mapHomologicalComplex _).map (liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))) =
      (betaCx G₂ G₂' Lc Ld β₂ (injectiveResolution X).cocomplex ≫
        (G₂'.mapHomologicalComplex _).map (liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X)))) ≫
        (NatTrans.mapHomologicalComplex α' _).app (injectiveResolution (Lc.obj X)).cocomplex := by
    ext n
    have h1 := h ((injectiveResolution X).cocomplex.X n)
    have h2 := α'.naturality ((liftLc Lc (injectiveResolution X) (injectiveResolution (Lc.obj X))).f n)
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, betaCx_f,
      NatTrans.mapHomologicalComplex_app_f, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h1).trans
      ((Category.assoc _ _ _).trans (congrArg (fun t => _ ≫ t) h2.symm)))
  rw [(injectiveResolution X).rightDerived_app_eq α q, (injectiveResolution (Lc.obj X)).rightDerived_app_eq α' q]
  simp only [bcMorGen, bcMorRes, Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc,
    Iso.inv_hom_id_assoc, HomologicalComplex.homologyFunctor_map]
  rw [← Category.assoc (Ld.map (HomologicalComplex.homologyMap _ q)), homologyMapIso_inv_nat, Category.assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, ← HomologicalComplex.homologyMap_comp_assoc, key]

include h in
/-- The same for `bcF`. -/
theorem bcF_tail (q : ℕ) {N : C} {N' : C'} (φ : Lc.obj N ⟶ N') :
    Ld.map ((NatTrans.rightDerived α q).app N) ≫ bcF G G' Lc Ld β q φ =
      bcF G₂ G₂' Lc Ld β₂ q φ ≫ (NatTrans.rightDerived α' q).app N' := by
  have h1 := bcMorGen_tail G₂ G G₂' G' Lc Ld β₂ β α α' h q N
  have h2 := (NatTrans.rightDerived α' q).naturality φ
  rw [bcF, bcF, reassoc_of% h1, Category.assoc, h2]

end Tail

section Leray

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D] {E : Type*} [Category E]
  [Abelian E] {C' : Type*} [Category C'] [Abelian C'] {D' : Type*} [Category D'] [Abelian D'] {E' : Type*}
  [Category E'] [Abelian E'] [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  [HasInjectiveResolutions C'] [HasInjectiveResolutions D']
  (F1 : C ⥤ D) [F1.Additive] [PreservesFiniteLimits F1] [F1.PreservesInjectiveObjects]
  (F2 : D ⥤ E) [F2.Additive] [PreservesFiniteLimits F2]
  (F1' : C' ⥤ D') [F1'.Additive] [PreservesFiniteLimits F1'] [F1'.PreservesInjectiveObjects]
  (F2' : D' ⥤ E') [F2'.Additive] [PreservesFiniteLimits F2']
  (eC : C ⥤ C') [eC.Additive] [eC.PreservesHomology] [eC.PreservesMonomorphisms] [eC.PreservesEpimorphisms]
  (eD : D ⥤ D') [eD.Additive] [eD.PreservesHomology] [eD.PreservesMonomorphisms] [eD.PreservesEpimorphisms]
  (eE : E ⥤ E') [eE.Additive] [eE.PreservesHomology] [eE.PreservesEpimorphisms]
  (β1 : F1 ⋙ eD ⟶ eC ⋙ F1') (β2 : F2 ⋙ eE ⟶ eD ⋙ F2')
  (F : C ⥤ E) [F.Additive] (F' : C' ⥤ E') [F'.Additive] (β : F ⋙ eE ⟶ eC ⋙ F')
  (e : F ≅ F1 ⋙ F2) (e' : F' ≅ F1' ⋙ F2')
  (h : ∀ X, eE.map (e.hom.app X) ≫ β2.app (F1.obj X) ≫ F2'.map (β1.app X) =
    β.app X ≫ e'.hom.app (eC.obj X))

/-- The horizontal paste of two cells. -/
def cell12 : (F1 ⋙ F2) ⋙ eE ⟶ eC ⋙ F1' ⋙ F2' where
  app X := β2.app (F1.obj X) ≫ F2'.map (β1.app X)
  naturality X Y f := by
    have h1 := β2.naturality (F1.map f)
    have h2 := β1.naturality f
    simp only [Functor.comp_map] at h1 h2 ⊢
    rw [reassoc_of% h1, Category.assoc, ← F2'.map_comp, h2, F2'.map_comp]

include h in
/-- **Relative one-row Leray commutes with base change** (abstract form, row `1`). -/
theorem relLeray_gen {N : C} {N' : C'} (φ : eC.obj N ⟶ N')
    (hN : ∀ q : ℕ, q ≠ 1 → IsZero ((F1.rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ 1 → IsZero ((F1'.rightDerived q).obj N')) (m : ℕ) {K : D} {K' : D'}
    (key : (F1.rightDerived 1).obj N ≅ K) (key' : (F1'.rightDerived 1).obj N' ≅ K') (w : eD.obj K ⟶ K')
    (hk : eD.map key.hom ≫ w = bcF F1 F1' eC eD β1 1 φ ≫ key'.hom) :
    eE.map ((rderIso e (m + 2)).app N ≪≫ relRowIso F1 F2 1 N hN (m + 1) ≪≫
        (F2.rightDerived (m + 1)).mapIso key).hom ≫ bcF F2 F2' eD eE β2 (m + 1) w =
      bcF F F' eC eE β (m + 2) φ ≫ ((rderIso e' (m + 2)).app N' ≪≫ relRowIso F1' F2' 1 N' hN' (m + 1) ≪≫
        (F2'.rightDerived (m + 1)).mapIso key').hom := by
  have h1 := bcF_tail F (F1 ⋙ F2) F' (F1' ⋙ F2') eC eE β (cell12 F1 F2 F1' F2' eC eD eE β1 β2) e.hom e'.hom h
    (m + 2) φ
  have h2 := relRowIso_bc F1 F2 F1' F2' eC eD eE β1 β2 (cell12 F1 F2 F1' F2' eC eD eE β1 β2) (fun _ => rfl) φ hN hN' m
  have h3 := bcF_left F2 F2' eD eE β2 (m + 1) key.hom w
  have h4 := bcF_right F2 F2' eD eE β2 (m + 1) (bcF F1 F1' eC eD β1 1 φ) key'.hom
  rw [hk, h4] at h3
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [h3, reassoc_of% h2]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h1).trans (Category.assoc _ _ _))

end Leray

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MHa =====
section

/-!
# S4-EtCup-A, STALK (K3): base change of relative Leray for three commuting squares of schemes

* `cell_tail`: the base change cell of a composite is the paste of the cells;
* **`relLeray_sq`**: `relLeray_gen` for the squares `(pi, pi')` and `(fb, fb')`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

theorem cellTail_alg {A B : Type*} [Category A] [Category B] (J : A ⥤ B) {X0 X1 : A} (p : X0 ≅ X1) {Y Y0 Y1 : B}
    (p' : Y0 ≅ Y1) (a : J.obj X0 ⟶ Y) (b : Y ⟶ Y0) (β : J.obj X1 ⟶ Y1)
    (H : a ≫ b ≫ p'.hom = J.map p.hom ≫ β) : J.map p.inv ≫ a ≫ b = β ≫ p'.inv := by
  rw [← cancel_epi (J.map p.hom), ← reassoc_of% H, p'.hom_inv_id, Category.comp_id, ← J.map_comp_assoc,
    p.hom_inv_id, J.map_id, Category.id_comp]

variable {Λ : Type} [CommRing Λ]

theorem pushComp'_rfl {A B C : Scheme.{0}} (g : A ⟶ B) (f : B ⟶ C) :
    (pushCompIso' Λ g f (g ≫ f) rfl).hom = (pushCompIso Λ g f).hom := by
  simp [pushCompIso', RamanujanPetersson.EtLeray.pushCongr]

section Sq

variable {P D S P' D' S' : Scheme.{0}} (pi : P ⟶ D) (fb : D ⟶ S) (pi' : P' ⟶ D') (fb' : D' ⟶ S') (gP : P' ⟶ P)
  (gD : D' ⟶ D) (h : S' ⟶ S) (w1 : pi' ≫ gD = gP ≫ pi) (w2 : fb' ≫ h = gD ≫ fb)
  (w : (pi' ≫ fb') ≫ h = gP ≫ pi ≫ fb)

theorem cell_tail (G : EtSh Λ P) :
    (pull h Λ).map ((pushCompIso Λ pi fb).inv.app G) ≫ (bcCell Λ gD h fb fb' w2).app ((push pi Λ).obj G) ≫
        (push fb' Λ).map ((bcCell Λ gP gD pi pi' w1).app G) =
      (bcCell Λ gP h (pi ≫ fb) (pi' ≫ fb') w).app G ≫ (pushCompIso Λ pi' fb').inv.app ((pull gP Λ).obj G) := by
  have H := bcCell_pasteH (Λ := Λ) gP gD h pi fb pi' fb' w1 w2 (pi ≫ fb) (pi' ≫ fb') rfl rfl w G
  rw [pushComp'_rfl, pushComp'_rfl] at H
  exact cellTail_alg (pull h Λ) ((pushCompIso Λ pi fb).app G) ((pushCompIso Λ pi' fb').app ((pull gP Λ).obj G)) _ _ _ H

/-- **Base change of the relative one-row Leray isomorphism** for squares of schemes. -/
theorem relLeray_sq [PreservesFiniteLimits (push pi Λ)] [PreservesFiniteLimits (push fb Λ)]
    [(push pi Λ).PreservesInjectiveObjects] [PreservesFiniteLimits (push pi' Λ)] [PreservesFiniteLimits (push fb' Λ)]
    [(push pi' Λ).PreservesInjectiveObjects] {N : EtSh Λ P} {N' : EtSh Λ P'} (φ : (pull gP Λ).obj N ⟶ N')
    (hN : ∀ q : ℕ, q ≠ 1 → IsZero (((push pi Λ).rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ 1 → IsZero (((push pi' Λ).rightDerived q).obj N')) (m : ℕ) {K : EtSh Λ D} {K' : EtSh Λ D'}
    (key : ((push pi Λ).rightDerived 1).obj N ≅ K) (key' : ((push pi' Λ).rightDerived 1).obj N' ≅ K')
    (v : (pull gD Λ).obj K ⟶ K')
    (hk : (pull gD Λ).map key.hom ≫ v =
      bcF (push pi Λ) (push pi' Λ) (pull gP Λ) (pull gD Λ) (bcCell Λ gP gD pi pi' w1) 1 φ ≫ key'.hom) :
    (pull h Λ).map ((rderIso (pushCompIso Λ pi fb).symm (m + 2)).app N ≪≫
        relRowIso (push pi Λ) (push fb Λ) 1 N hN (m + 1) ≪≫ ((push fb Λ).rightDerived (m + 1)).mapIso key).hom ≫
        bcF (push fb Λ) (push fb' Λ) (pull gD Λ) (pull h Λ) (bcCell Λ gD h fb fb' w2) (m + 1) v =
      bcF (push (pi ≫ fb) Λ) (push (pi' ≫ fb') Λ) (pull gP Λ) (pull h Λ)
          (bcCell Λ gP h (pi ≫ fb) (pi' ≫ fb') w) (m + 2) φ ≫
        ((rderIso (pushCompIso Λ pi' fb').symm (m + 2)).app N' ≪≫
          relRowIso (push pi' Λ) (push fb' Λ) 1 N' hN' (m + 1) ≪≫ ((push fb' Λ).rightDerived (m + 1)).mapIso key').hom :=
  relLeray_gen (push pi Λ) (push fb Λ) (push pi' Λ) (push fb' Λ) (pull gP Λ) (pull gD Λ) (pull h Λ)
    (bcCell Λ gP gD pi pi' w1) (bcCell Λ gD h fb fb' w2) (push (pi ≫ fb) Λ) (push (pi' ≫ fb') Λ)
    (bcCell Λ gP h (pi ≫ fb) (pi' ≫ fb') w) (pushCompIso Λ pi fb).symm (pushCompIso Λ pi' fb').symm
    (cell_tail pi fb pi' fb' gP gD h w1 w2 w) φ hN hN' m key key' v hk

/-- `relLeray_sq` with the composites as variables. -/
theorem relLeray_sqT (fbT : P ⟶ S) (ht : fbT = pi ≫ fb) (fbT' : P' ⟶ S') (ht' : fbT' = pi' ≫ fb')
    (wT : fbT' ≫ h = gP ≫ fbT) (e : push fbT Λ ≅ push pi Λ ⋙ push fb Λ) (he : HEq e (pushCompIso Λ pi fb).symm)
    (e' : push fbT' Λ ≅ push pi' Λ ⋙ push fb' Λ) (he' : HEq e' (pushCompIso Λ pi' fb').symm)
    [PreservesFiniteLimits (push pi Λ)] [PreservesFiniteLimits (push fb Λ)]
    [(push pi Λ).PreservesInjectiveObjects] [PreservesFiniteLimits (push pi' Λ)] [PreservesFiniteLimits (push fb' Λ)]
    [(push pi' Λ).PreservesInjectiveObjects] {N : EtSh Λ P} {N' : EtSh Λ P'} (φ : (pull gP Λ).obj N ⟶ N')
    (hN : ∀ q : ℕ, q ≠ 1 → IsZero (((push pi Λ).rightDerived q).obj N))
    (hN' : ∀ q : ℕ, q ≠ 1 → IsZero (((push pi' Λ).rightDerived q).obj N')) (m : ℕ) {K : EtSh Λ D} {K' : EtSh Λ D'}
    (key : ((push pi Λ).rightDerived 1).obj N ≅ K) (key' : ((push pi' Λ).rightDerived 1).obj N' ≅ K')
    (v : (pull gD Λ).obj K ⟶ K')
    (hk : (pull gD Λ).map key.hom ≫ v =
      bcF (push pi Λ) (push pi' Λ) (pull gP Λ) (pull gD Λ) (bcCell Λ gP gD pi pi' w1) 1 φ ≫ key'.hom) :
    (pull h Λ).map ((rderIso e (m + 1 + 1)).app N ≪≫
        relRowIso (push pi Λ) (push fb Λ) 1 N hN (m + 1) ≪≫ ((push fb Λ).rightDerived (m + 1)).mapIso key).hom ≫
        bcF (push fb Λ) (push fb' Λ) (pull gD Λ) (pull h Λ) (bcCell Λ gD h fb fb' w2) (m + 1) v =
      bcF (push fbT Λ) (push fbT' Λ) (pull gP Λ) (pull h Λ) (bcCell Λ gP h fbT fbT' wT) (m + 1 + 1) φ ≫
        ((rderIso e' (m + 1 + 1)).app N' ≪≫
          relRowIso (push pi' Λ) (push fb' Λ) 1 N' hN' (m + 1) ≪≫ ((push fb' Λ).rightDerived (m + 1)).mapIso key').hom := by
  subst ht ht'
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq he'
  exact relLeray_sq pi fb pi' fb' gP gD h w1 w2 wT φ hN hN' m key key' v hk

end Sq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DiagZ =====
section

/-!
# S4-EtCup-A, STALK (D, Z-level, generic): the cube of extension-by-zero base changes

All schemes and maps are variables (cheap kernel checks; the concrete instance is taken by unification).
For four pullback squares `sq1 : (a1, j₁, j, b1)`, `sq2 : (a2, j'', j₁, b2)`, `sq3 : (κa1, j₂, j, κb1)`,
`sq4 : (κa2, j'', j₂, κb2)` with `h : a2 ≫ a1 = κa2 ≫ κa1`, `hb : κb2 ≫ κb1 = b2 ≫ b1`:
* `cubeInv` (pure category): the inverted form of a cube relation;
* `cubeZ_gen`: `sqQ ≫ b2^*(sq1) ≫ sq2 ≫ j''_!(δ) = κb2^*(sq3) ≫ sq4` for `δ = (a2^* a1^* ≅ κa2^* κa1^*)`,
  from EtArithA `cubeJ_gen`;
* **`cubeZu_gen`**: its adjoint form with the units of `b1^* ⊣ b1_*`, `κb2^* ⊣ κb2_*` and `bcCell` (the `hZ`
  input of `EtCupA.pasteP`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB2T

/-- Pure category: invert a cube relation `L1 ≫ L2 ≫ L3 ≫ L4 = R1 ≫ R2 ≫ R3`. -/
theorem cubeInv {C : Type*} [Category C] {P0 P1 P2 P3 P4 Q Q1 : C}
    (S : P0 ⟶ P1) (s1 : P1 ⟶ P2) (s2 : P2 ⟶ P3) (M : P3 ⟶ P4) (s3 : P0 ⟶ Q1) (s4 : Q1 ⟶ P4)
    (L1 : P4 ⟶ P3) (L2 : P3 ⟶ P2) (L3 : P2 ⟶ P1) (L4 : P1 ⟶ Q) (R1 : P4 ⟶ Q1) (R2 : Q1 ⟶ P0)
    (R3 : P0 ⟶ Q) (L4' : Q ⟶ P1)
    (hM : M ≫ L1 = 𝟙 P3) (h2 : s2 ≫ L2 = 𝟙 P2) (h1 : s1 ≫ L3 = 𝟙 P1) (hS : S ≫ L4 = R3)
    (h4 : s4 ≫ R1 = 𝟙 Q1) (h3 : s3 ≫ R2 = 𝟙 P0) (hc : L1 ≫ L2 ≫ L3 ≫ L4 = R1 ≫ R2 ≫ R3)
    (hL4 : L4 ≫ L4' = 𝟙 P1) (hL3 : L3 ≫ s1 = 𝟙 P2) (hL2 : L2 ≫ s2 = 𝟙 P3) (hL1 : L1 ≫ M = 𝟙 P4) :
    S ≫ s1 ≫ s2 ≫ M = s3 ≫ s4 := by
  have hW : L1 ≫ L2 ≫ L3 ≫ L4 ≫ L4' ≫ s1 ≫ s2 ≫ M = 𝟙 P4 := by
    rw [reassoc_of% hL4, reassoc_of% hL3, reassoc_of% hL2, hL1]
  have hX : S ≫ s1 ≫ s2 ≫ M ≫ L1 ≫ L2 ≫ L3 ≫ L4 = R3 := by
    rw [reassoc_of% hM, reassoc_of% h2, reassoc_of% h1, hS]
  have hY : s3 ≫ s4 ≫ L1 ≫ L2 ≫ L3 ≫ L4 = R3 := by
    rw [hc, reassoc_of% h4, reassoc_of% h3]
  have e := congrArg (· ≫ L4' ≫ s1 ≫ s2 ≫ M) (hX.trans hY.symm)
  simp only [Category.assoc] at e
  rw [hW] at e
  simpa only [Category.comp_id] using e

universe u

variable {Λ : Type u} [CommRing Λ]
  {U Z U₁ Z₁ U₂ Z₂ U'' Z'' : Scheme.{u}} (j : U ⟶ Z) (j₁ : U₁ ⟶ Z₁) (j₂ : U₂ ⟶ Z₂) (j'' : U'' ⟶ Z'')
  [Etale j] [Etale j₁] [Etale j₂] [Etale j'']
  {a1 : U₁ ⟶ U} {b1 : Z₁ ⟶ Z} {a2 : U'' ⟶ U₁} {b2 : Z'' ⟶ Z₁} {κa1 : U₂ ⟶ U} {κb1 : Z₂ ⟶ Z}
  {κa2 : U'' ⟶ U₂} {κb2 : Z'' ⟶ Z₂}
  (sq1 : IsPullback a1 j₁ j b1) (sq2 : IsPullback a2 j'' j₁ b2) (sq3 : IsPullback κa1 j₂ j κb1)
  (sq4 : IsPullback κa2 j'' j₂ κb2) (h : a2 ≫ a1 = κa2 ≫ κa1) (hb : κb2 ≫ κb1 = b2 ≫ b1)

theorem pullCongr_hh {X Y : Scheme.{u}} {f f' : X ⟶ Y} (p : f = f') (p' : f' = f) (F : EtSh Λ Y) :
    (pullCongr Λ p).hom.app F ≫ (pullCongr Λ p').hom.app F = 𝟙 _ := by
  subst p
  simp [pullCongr]

theorem pullCongr_hh_assoc {X Y : Scheme.{u}} {f f' : X ⟶ Y} (p : f = f') (p' : f' = f) (F : EtSh Λ Y)
    {W : EtSh Λ X} (k : (pull f Λ).obj F ⟶ W) :
    (pullCongr Λ p).hom.app F ≫ (pullCongr Λ p').hom.app F ≫ k = k := by
  rw [← Category.assoc, pullCongr_hh, Category.id_comp]

theorem pci'_hom_app {A B C : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (e : gf = g ≫ f)
    (F : EtSh Λ C) :
    (pullCompIso' Λ g f gf e).hom.app F = (pullCongr Λ e).hom.app F ≫ (pullCompIso Λ g f).hom.app F :=
  rfl

/-- **The Z-level cube** (transposed form). -/
theorem cubeZ_gen (E : EtSh Λ U)
    (δ : (pull a2 Λ).obj ((pull a1 Λ).obj E) ⟶ (pull κa2 Λ).obj ((pull κa1 Λ).obj E))
    (hδ : δ = (pullCompIso Λ a2 a1).inv.app E ≫ (pullCongr Λ h).hom.app E ≫
      (pullCompIso Λ κa2 κa1).hom.app E) :
    (Mate.sqQ (Λ := Λ) b2 κb1 b1 κb2 hb).hom.app ((lsh j Λ).obj E) ≫
      (pull b2 Λ).map (pullLshSq sq1 E).hom ≫ (pullLshSq sq2 ((pull a1 Λ).obj E)).hom ≫
        (lsh j'' Λ).map δ =
    (pull κb2 Λ).map (pullLshSq sq3 E).hom ≫ (pullLshSq sq4 ((pull κa1 Λ).obj E)).hom := by
  have hc := cubeJ_gen (Λ := Λ) j j₁ j₂ j'' a1 b1 sq1.w a2 b2 sq2.w κa1 κb1 sq3.w κa2 κb2 sq4.w h.symm hb E
  rw [← pullLshSq_inv_eq sq1, ← pullLshSq_inv_eq sq2, ← pullLshSq_inv_eq sq3, ← pullLshSq_inv_eq sq4,
    ← pullCompIso_eq', ← pullCompIso_eq'] at hc
  subst hδ
  have I1 : ((pullCompIso Λ a2 a1).inv.app E ≫ (pullCongr Λ h).hom.app E ≫
      (pullCompIso Λ κa2 κa1).hom.app E) ≫ (pullCompIso Λ κa2 κa1).inv.app E ≫
        (pullCompIso' Λ a2 a1 (κa2 ≫ κa1) h.symm).hom.app E = 𝟙 _ := by
    rw [pci'_hom_app, Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc, pullCongr_hh_assoc,
      Iso.inv_hom_id_app]
  have I2 : ((pullCompIso Λ κa2 κa1).inv.app E ≫ (pullCompIso' Λ a2 a1 (κa2 ≫ κa1) h.symm).hom.app E) ≫
      (pullCompIso Λ a2 a1).inv.app E ≫ (pullCongr Λ h).hom.app E ≫
        (pullCompIso Λ κa2 κa1).hom.app E = 𝟙 _ := by
    rw [pci'_hom_app]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_app_assoc, pullCongr_hh_assoc, Iso.inv_hom_id_app]
    try rfl
  refine cubeInv _ _ _ _ _ _ _ _ _ _ _ _ _
    ((pullCompIso' Λ b2 b1 (κb2 ≫ κb1) hb).hom.app ((lsh j Λ).obj E)) ?_ (Iso.hom_inv_id _) ?_ ?_
    (Iso.hom_inv_id _) ?_ hc (Iso.inv_hom_id_app _ _) ?_ (Iso.inv_hom_id _) ?_
  · rw [← Functor.map_comp, I1]
    exact CategoryTheory.Functor.map_id _ _
  · rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    try rfl
  · rw [Mate.sqQ_hom_app, Category.assoc, Category.assoc, ← Category.assoc (f := (pullCongr Λ hb).hom.app _),
      ← pci'_hom_app, Iso.hom_inv_id_app, Category.comp_id]
  · rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    try rfl
  · rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    try rfl
  · rw [← Functor.map_comp, I2]
    exact CategoryTheory.Functor.map_id _ _

/-- **The Z-level cube, adjoint form** (the `hZ` input of `pasteP`; the unit composites have the plain sources
`j_! E`, `j₂_! κa1^* E`, as in `diagP`). -/
theorem cubeZu_gen (E : EtSh Λ U)
    (δ : (pull a2 Λ).obj ((pull a1 Λ).obj E) ⟶ (pull κa2 Λ).obj ((pull κa1 Λ).obj E))
    (hδ : δ = (pullCompIso Λ a2 a1).inv.app E ≫ (pullCongr Λ h).hom.app E ≫
      (pullCompIso Λ κa2 κa1).hom.app E) :
    (pull κb1 Λ).map (CategoryStruct.comp (X := (lsh j Λ).obj E) ((pullAdj b1 Λ).unit.app ((lsh j Λ).obj E))
        ((push b1 Λ).map (pullLshSq sq1 E).hom)) ≫
      (bcCell Λ b2 κb1 b1 κb2 hb).app ((lsh j₁ Λ).obj ((pull a1 Λ).obj E)) ≫
      (push κb2 Λ).map ((pullLshSq sq2 ((pull a1 Λ).obj E)).hom ≫ (lsh j'' Λ).map δ) =
    (pullLshSq sq3 E).hom ≫ CategoryStruct.comp (X := (lsh j₂ Λ).obj ((pull κa1 Λ).obj E))
      ((pullAdj κb2 Λ).unit.app ((lsh j₂ Λ).obj ((pull κa1 Λ).obj E)))
      ((push κb2 Λ).map (pullLshSq sq4 ((pull κa1 Λ).obj E)).hom) := by
  apply ((pullAdj κb2 Λ).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.counit_naturality, Adjunction.counit_naturality_assoc,
    Adjunction.left_triangle_components_assoc]
  rw [reassoc_of% (bcCell_counit Λ b2 κb1 b1 κb2 hb ((lsh j₁ Λ).obj ((pull a1 Λ).obj E)))]
  have hn := (Mate.sqQ (Λ := Λ) b2 κb1 b1 κb2 hb).hom.naturality (X := (lsh j Λ).obj E)
    (Y := (push b1 Λ).obj ((lsh j₁ Λ).obj ((pull a1 Λ).obj E)))
    ((pullAdj b1 Λ).unit.app ((lsh j Λ).obj E) ≫ (push b1 Λ).map (pullLshSq sq1 E).hom)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at hn
  have hin : (pull b2 Λ).map ((pull b1 Λ).map ((pullAdj b1 Λ).unit.app ((lsh j Λ).obj E))) ≫
      (pull b2 Λ).map ((pull b1 Λ).map ((push b1 Λ).map (pullLshSq sq1 E).hom)) ≫
      (pull b2 Λ).map ((pullAdj b1 Λ).counit.app ((lsh j₁ Λ).obj ((pull a1 Λ).obj E))) =
      (pull b2 Λ).map (pullLshSq sq1 E).hom := by
    have hcn := (pullAdj b1 Λ).counit.naturality (X := (pull b1 Λ).obj ((lsh j Λ).obj E))
      (Y := (lsh j₁ Λ).obj ((pull a1 Λ).obj E)) (pullLshSq sq1 E).hom
    rw [Functor.comp_map, Functor.id_map] at hcn
    rw [← Functor.map_comp, ← Functor.map_comp, hcn]
    exact congrArg (pull b2 Λ).map ((pullAdj b1 Λ).left_triangle_components_assoc _ _)
  rw [reassoc_of% hn, reassoc_of% hin]
  exact cubeZ_gen j j₁ j₂ j'' sq1 sq2 sq3 sq4 h hb E δ hδ

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Ta =====
section

/-!
# S4-EtCup-A, STALK (T): identity squares and sections of base changes

* `isIso_bcS_of_isIso`: `bcS` along isomorphisms is an isomorphism;
* **`bcS_one`**: `bcS` of an identity square is the identity constraint;
* `secL`, **`secSq`**: for a section `σ` of `gS : S ⟶ B`, the cartesian morphism `c ⟶ c.baseChange gS` over `σ`;
* **`secPaste`**: pasting a square over a section with a base change square gives the identity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

/-- An idempotent isomorphism is the identity (up to the constraint `i`). -/
theorem one_alg {C : Type*} [Category C] {U : C ⥤ C} (i : U ≅ 𝟭 C) {M : C} (e : U.obj M ⟶ M) [IsIso e]
    (pc : U.obj M ⟶ U.obj (U.obj M)) (hp : pc ≫ i.hom.app (U.obj M) = 𝟙 _) (h : pc ≫ U.map e ≫ e = e) :
    e = i.hom.app M := by
  have hn : U.map e ≫ i.hom.app M = i.hom.app (U.obj M) ≫ e := i.hom.naturality e
  have h1 : pc ≫ U.map e = 𝟙 _ := by
    rw [← cancel_mono e, Category.assoc, h, Category.id_comp]
  have h2 : (pc ≫ U.map e) ≫ i.hom.app M = e := by
    rw [Category.assoc, hn, reassoc_of% hp]
  rw [← h2, h1, Category.id_comp]

section Sec

end Sec

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Tc2 =====
section

/-!
# S4-EtCup-A, STALK (T): **`openSq_bc`**: the forget map of `R^q f_!` commutes with `bcS`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

section Gen

variable {X P B X' P' B' U : Type*} [Category X] [Category P] [Category B] [Category X'] [Category P'] [Category B']
  [Category U] {E : X ⥤ P} {R : P ⥤ B} {E' : X' ⥤ P'} {R' : P' ⥤ B'} {GX : X ⥤ X'} {GP : P ⥤ P'} {GB : B ⥤ B'}
  {J : X ⥤ U} {Eu : U ⥤ P} {Gk : U ⥤ X'}

/-- `CptSq.bcS` for general functors. -/
def bcSg (β : R ⋙ GB ⟶ GP ⋙ R') (η : E ⋙ GP ⟶ GX ⋙ E') : (E ⋙ R) ⋙ GB ⟶ GX ⋙ (E' ⋙ R') :=
  (Functor.associator E R GB).hom ≫ Functor.whiskerLeft E β ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight η R' ≫ (Functor.associator _ _ _).hom

theorem bcSg_app (β : R ⋙ GB ⟶ GP ⋙ R') (η : E ⋙ GP ⟶ GX ⋙ E') (y : X) :
    (bcSg β η).app y = β.app (E.obj y) ≫ R'.map (η.app y) := by
  simp [bcSg]

/-- `rForget` for general functors. -/
def rFg (φ : J ⋙ Eu ⟶ E) (R : P ⥤ B) : J ⋙ (Eu ⋙ R) ⟶ E ⋙ R := Functor.whiskerRight φ R

theorem openBc_gen (β : R ⋙ GB ⟶ GP ⋙ R') (η : E ⋙ GP ⟶ GX ⋙ E') (φ : J ⋙ Eu ⟶ E) (ηu : Eu ⋙ GP ⟶ Gk ⋙ E')
    (G : X) (r : Gk.obj (J.obj G) ⟶ GX.obj G)
    (h : GP.map (φ.app G) ≫ η.app G = ηu.app (J.obj G) ≫ E'.map r) :
    GB.map ((rFg φ R).app G) ≫ (bcSg β η).app G = (bcSg β ηu).app (J.obj G) ≫ (E' ⋙ R').map r := by
  have h1 : GB.map (R.map (φ.app G)) ≫ β.app (E.obj G) = β.app (Eu.obj (J.obj G)) ≫ R'.map (GP.map (φ.app G)) :=
    β.naturality (φ.app G)
  have h2 : (rFg φ R).app G = R.map (φ.app G) := rfl
  rw [bcSg_app, bcSg_app, h2, reassoc_of% h1, ← R'.map_comp, h, R'.map_comp, Category.assoc]
  rfl

/-- `openBc_gen` with every functor and every map in a second spelling (the equations are `rfl` in the application, and
the kernel compares no composition of sheaf maps). -/
theorem openBc_abs (β : R ⋙ GB ⟶ GP ⋙ R') (η : E ⋙ GP ⟶ GX ⋙ E') (φ : J ⋙ Eu ⟶ E) (ηu : Eu ⋙ GP ⟶ Gk ⋙ E')
    (G : X) (κ : J ⋙ Gk ⟶ GX) (h : GP.map (φ.app G) ≫ η.app G = ηu.app (J.obj G) ≫ E'.map (κ.app G))
    {RE : X ⥤ B} (h1 : RE = E ⋙ R) {RE' : X' ⥤ B'} (h2 : RE' = E' ⋙ R') {RU : U ⥤ B} (h3 : RU = Eu ⋙ R)
    {Gk' : U ⥤ X'} (h4 : Gk' = Gk) (b : RE ⋙ GB ⟶ GX ⋙ RE') (hb : HEq b (bcSg β η))
    (b' : RU ⋙ GB ⟶ Gk' ⋙ RE') (hb' : HEq b' (bcSg β ηu)) (w : J ⋙ RU ⟶ RE) (hw : HEq w (rFg φ R))
    (t : (Gk' ⋙ RE').obj (J.obj G) ⟶ (GX ⋙ RE').obj G) (ht : HEq t (RE'.map (κ.app G))) :
    GB.map (w.app G) ≫ b.app G = b'.app (J.obj G) ≫ t := by
  subst h1 h2 h3 h4
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hb'
  obtain rfl := eq_of_heq hw
  obtain rfl := eq_of_heq ht
  exact openBc_gen β η φ ηu G (κ.app G) h

end Gen

attribute [local instance 2000] Etale.instOfIsOpenImmersion

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtPD2_B_Surj =====
section

/-!
# S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`

For `G` lisse on `Spec K[x, y]`, pulled back to the tower model `A² = An K 2` along `a2Iso`:
* `qA2`: `a2Iso^* q_G : a2Iso^* G ↠ (N_G)_{A²}` (`epi_qA2`, `qA2_natural`; `pullConst_natural`);
* `hcMapU_qA2_surjective`: `H⁴_c(A², qA2)` is onto (right exactness of `H⁴_c`, as `H⁵_c(A², -) = 0`);
* **`cA2`**: `H⁴_c(A², a2Iso^* G) →ₗ[Λ] N_G = (G_η̄)_{π₁}`, `H⁴_c(A², qA2)` followed by `hc4Equiv` and the
  Eilenberg-Watts identification `HcFun.iotaEquiv` (trace `trA2`).
`cA2_surjective` is in `Def_RP_EtPD2_B_SurjP`, `cA2_natural` in `Def_RP_EtPD2_B_Nat`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

/-- `f^*` of constant sheaves is natural in the value. -/
theorem pullConst_natural {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}} (f : X ⟶ Y) {M N : ModuleCat.{0} Λ}
    (g : M ⟶ N) :
    (pull f Λ).map ((constantSheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)).map g) ≫ (pullConst Λ f N).hom =
      (pullConst Λ f M).hom ≫ (constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).map g :=
  (pullConstIso Λ f).hom.naturality g

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtCupA_Td =====
section

/-!
# S4-EtCup-A, STALK (T): coherence of the pullbacks of the twists `Λ(n)`

* `pullUnit_comp'`, `pullUnit_one'`: `pullUnit` for composites and for the identity;
* **`twTrivL_pull`**: `twPull` in terms of `twTrivL` and `pullUnit`;
* `twPull_comp'`, `twPull_sec`: `twPull` for composites and for sections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

section Unit

variable (Λ : Type) [CommRing Λ]

/-- `pullUnit_comp_inv` with the constraint as a variable (KERNEL RULE s14). -/
theorem pullUnit_comp_aux {A B C : Scheme.{0}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (e : gf = g ≫ f)
    (i : pull gf Λ ≅ pull f Λ ⋙ pull g Λ) (hi : i = pullCompIso' Λ g f gf e) :
    i.inv.app (unitSh Λ C) ≫ (pullUnit Λ gf).inv = (pull g Λ).map (pullUnit Λ f).inv ≫ (pullUnit Λ g).inv := by
  subst e
  have hi' : i = pullCompIso Λ g f := hi.trans (EtArithB2T.pullCompIso_eq' (Λ := Λ) g f).symm
  subst hi'
  exact pullUnit_comp_inv (Λ := Λ) g f

theorem pullUnit_comp' {A B C : Scheme.{0}} (g : A ⟶ B) (f : B ⟶ C) (gf : A ⟶ C) (e : gf = g ≫ f) :
    (pullCompIso' Λ g f gf e).inv.app (unitSh Λ C) ≫ (pullUnit Λ gf).inv =
      (pull g Λ).map (pullUnit Λ f).inv ≫ (pullUnit Λ g).inv :=
  pullUnit_comp_aux Λ g f gf e _ rfl

theorem pullUnit_one' (B : Scheme.{0}) : (pullUnit Λ (𝟙 B)).inv = (pullIdIso Λ B).hom.app (unitSh Λ B) := by
  refine one_alg (pullIdIso Λ B) _
    ((pullCompIso' Λ (𝟙 B) (𝟙 B) (𝟙 B) (Category.id_comp _).symm).hom.app (unitSh Λ B)) (pullIdIso_left (𝟙 B) _) ?_
  rw [← pullUnit_comp' Λ (𝟙 B) (𝟙 B) (𝟙 B) (Category.id_comp _).symm, Iso.hom_inv_id_app_assoc]

end Unit

theorem twSec_alg {X Y : Type*} [Category X] [Category Y] (Bf : X ⥤ Y) (G : Y ⥤ X) (pc : Bf ⋙ G ⟶ 𝟭 X) {tX uX : X}
    {tY uY : Y} (sX : tX ⟶ uX) [Mono sX] (sY : tY ⟶ uY) (τf : Bf.obj tX ⟶ tY) (τg : G.obj tY ⟶ tX)
    (pf : Bf.obj uX ⟶ uY) (pg : G.obj uY ⟶ uX) (hf : Bf.map sX ≫ pf = τf ≫ sY) (hg : G.map sY ≫ pg = τg ≫ sX)
    (hp : G.map pf ≫ pg = pc.app uX) : pc.app tX = G.map τf ≫ τg := by
  have hn : G.map (Bf.map sX) ≫ pc.app uX = pc.app tX ≫ sX := pc.naturality sX
  rw [← cancel_mono sX, Category.assoc, ← hg, ← G.map_comp_assoc, ← hf, G.map_comp, Category.assoc, hp, hn]

theorem twComp_alg {X Y Z : Type*} [Category X] [Category Y] [Category Z] (A : Z ⥤ X) (Bf : Z ⥤ Y) (G : Y ⥤ X)
    (pc : Bf ⋙ G ⟶ A) {tZ uZ : Z} {tY uY : Y} {tX uX : X} (sZ : tZ ⟶ uZ) (sY : tY ⟶ uY) (sX : tX ⟶ uX) [Mono sX]
    (τf : Bf.obj tZ ⟶ tY) (τg : G.obj tY ⟶ tX) (τ : A.obj tZ ⟶ tX) (pf : Bf.obj uZ ⟶ uY) (pg : G.obj uY ⟶ uX)
    (p : A.obj uZ ⟶ uX) (hf : Bf.map sZ ≫ pf = τf ≫ sY) (hg : G.map sY ≫ pg = τg ≫ sX) (h : A.map sZ ≫ p = τ ≫ sX)
    (hp : pc.app uZ ≫ p = G.map pf ≫ pg) : pc.app tZ ≫ τ = G.map τf ≫ τg := by
  have hn : G.map (Bf.map sZ) ≫ pc.app uZ = pc.app tZ ≫ A.map sZ := pc.naturality sZ
  rw [← cancel_mono sX, Category.assoc, Category.assoc, ← h, ← hg, ← G.map_comp_assoc, ← hf, G.map_comp,
    Category.assoc, ← hp, reassoc_of% hn]

end RamanujanPetersson.EtCupA

end

end


