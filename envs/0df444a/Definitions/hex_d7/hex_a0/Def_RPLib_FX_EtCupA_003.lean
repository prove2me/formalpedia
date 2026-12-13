-- Prove2me | Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
-- name    : RPLib_FX_EtCupA_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:30:03.091284+00:00
-- url     : https://prove2.me/theorems/d7a0224e-73b8-55ef-b8ae-1c09c27f87f3
-- title:
--   The relative cup pairing of an open curve over a base, library file 003
-- statement:
--   File 003 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_A_CubeI`: S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube
--   * `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
--   * `S4.Def_RP_EtCupA_Sq`: S4-EtCup-A, part 6 (STALK framework): cartesian morphisms of compactifications
--   * `S4.Def_RP_EtCupA_SqProd`: S4-EtCup-A, part 7 (STALK framework): products and base changes of cartesian morphisms
--   * `S4.Def_RP_EtCupA_SqComp`: S4-EtCup-A, STALK (K2, L2): composite squares of compactifications
--   * `S4.Def_RP_EtArith_P_H0Lsh`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)
--   * `S4.Def_RP_EtPBC_C4_ResProj`: S4-EtPBC-C4, part 18: the `res`-form projection cell vs base change (F2 of the bcMor compatibility)
--   * `S4.Def_RP_EtCupA_KLam`: S4-EtCup-A, STALK (K1a): `lam` commutes with the extension-by-zero cell of any square
--   * `S4.Def_RP_EtCupA_KKapA`: S4-EtCup-A, STALK (K1b, part A): the tensor factor of `kappaIso` under a `CptSq`
--   * `S4.Def_RP_EtArith_A_CubeJ`: S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube
--   * `S4.Def_RP_EtArith_A_ExtCube`: S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports
--   * `S4.Def_RP_EtCupA_SqCan`: S4-EtCup-A, STALK (K2, L5): the canonical cartesian squares (iterated and base change)
--   * `S4.Def_RP_EtCupA_SqCanI`: S4-EtCup-A, STALK (K2, L6): the cartesian square of a `CptIso`
--   * `S4.Def_RP_EtCupA_CmpD`: S4-EtCup-A: `cmp`, composition with a regular head
--   * `S4.Def_RP_EtCupA_MHe`: S4-EtCup-A, STALK (K3): `bcS` in terms of `bcF`
--   * `S4.Def_RP_EtCupA_MC`: S4-EtCup-A, STALK (K3, sheaf instance): restriction of `c.ext G` to the open part
--   * `S4.Def_RP_EtArith_C1_PsiA`: S4-EtArith-C1, R3c-1 (PsiA): the transport cells restricted to the open (generic)
--   * `S4.Def_RP_EtCupA_MD`: S4-EtCup-A, STALK (K3, sheaf instance): base change of an isomorphism characterised on the open part
--   * `S4.Def_RP_EtCupA_MEa`: S4-EtCup-A, STALK (K3, sheaf instance): `bcS` in unbundled variables
--   * `S4.Def_RP_EtCupA_MA`: S4-EtCup-A, STALK (K3, sheaf instance): generic lemmas for the characterisation of `keyIso`
--   * `S4.Def_RP_EtCupA_MBa`: S4-EtCup-A, STALK (K3, sheaf instance): the closed core of `keyIso` is a base change morphism
--   * `S4.Def_RP_EtCupA_MB`: S4-EtCup-A, STALK (K3, sheaf instance): the closed core of `keyIso` is a base change morphism
--   * `S4.Def_RP_EtCupA_MEac`: S4-EtCup-A, STALK (K3, sheaf instance): `closedGen` as a base change morphism
--   * `S4.Def_RP_EtCupA_MEb`: S4-EtCup-A, STALK (K3, sheaf instance): the closed part of `keyIso` as a base change morphism
--   * `S4.Def_RP_EtCupA_MEd`: S4-EtCup-A, STALK (K3, sheaf instance): pasting of `bcS` without the identity constraints
--   * `S4.Def_RP_EtCupA_MF`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso`
--   * `S4.Def_RP_EtCupA_DC`: S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal
--   * `S4.Def_RP_EtCupA_Ta`: S4-EtCup-A, STALK (T): identity squares and sections of base changes
--   * `S4.Def_RP_EtCupA_Fa`: S4-EtCup-A, STALK (F): base change along a square with cartesian ambient scheme is an isomorphism
--   * `S4.Def_RP_EtCupA_Tc`: S4-EtCup-A, STALK (T): the forget map of an open compactification under base change
--   * `S4.Def_RP_EtCupA_Rel`: S4-EtCup-A, part 4: the relative cup pairing for relative curves with fibres in `A^1`
--   * `S4.Def_RP_EtCupA_Tf`: S4-EtCup-A, STALK (T): the trace of `A^1 × S ⟶ S` at a rational point
--   * `S4.Def_RP_EtCupA_Fc`: S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**
--   * `S4.Def_RP_EtCupA_Ge`: S4-EtCup-A, STALK: the consumer form
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_2b.hex_69.Def_RPLib_FX_Degen_001
import Definitions.hex_4c.hex_91.Def_RPLib_FX_EtArithA_006

/-!
# The relative cup pairing of an open curve over a base, library file 003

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

* `S4.Def_RP_EtArith_A_CubeI`: S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube
* `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
* `S4.Def_RP_EtCupA_Sq`: S4-EtCup-A, part 6 (STALK framework): cartesian morphisms of compactifications
* `S4.Def_RP_EtCupA_SqProd`: S4-EtCup-A, part 7 (STALK framework): products and base changes of cartesian morphisms
* `S4.Def_RP_EtCupA_SqComp`: S4-EtCup-A, STALK (K2, L2): composite squares of compactifications
* `S4.Def_RP_EtArith_P_H0Lsh`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)
* `S4.Def_RP_EtPBC_C4_ResProj`: S4-EtPBC-C4, part 18: the `res`-form projection cell vs base change (F2 of the bcMor compatibility)
* `S4.Def_RP_EtCupA_KLam`: S4-EtCup-A, STALK (K1a): `lam` commutes with the extension-by-zero cell of any square
* `S4.Def_RP_EtCupA_KKapA`: S4-EtCup-A, STALK (K1b, part A): the tensor factor of `kappaIso` under a `CptSq`
* `S4.Def_RP_EtArith_A_CubeJ`: S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube
* `S4.Def_RP_EtArith_A_ExtCube`: S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports
* `S4.Def_RP_EtCupA_SqCan`: S4-EtCup-A, STALK (K2, L5): the canonical cartesian squares (iterated and base change)
* `S4.Def_RP_EtCupA_SqCanI`: S4-EtCup-A, STALK (K2, L6): the cartesian square of a `CptIso`
* `S4.Def_RP_EtCupA_CmpD`: S4-EtCup-A: `cmp`, composition with a regular head
* `S4.Def_RP_EtCupA_MHe`: S4-EtCup-A, STALK (K3): `bcS` in terms of `bcF`
* `S4.Def_RP_EtCupA_MC`: S4-EtCup-A, STALK (K3, sheaf instance): restriction of `c.ext G` to the open part
* `S4.Def_RP_EtArith_C1_PsiA`: S4-EtArith-C1, R3c-1 (PsiA): the transport cells restricted to the open (generic)
* `S4.Def_RP_EtCupA_MD`: S4-EtCup-A, STALK (K3, sheaf instance): base change of an isomorphism characterised on the open part
* `S4.Def_RP_EtCupA_MEa`: S4-EtCup-A, STALK (K3, sheaf instance): `bcS` in unbundled variables
* `S4.Def_RP_EtCupA_MA`: S4-EtCup-A, STALK (K3, sheaf instance): generic lemmas for the characterisation of `keyIso`
* `S4.Def_RP_EtCupA_MBa`: S4-EtCup-A, STALK (K3, sheaf instance): the closed core of `keyIso` is a base change morphism
* `S4.Def_RP_EtCupA_MB`: S4-EtCup-A, STALK (K3, sheaf instance): the closed core of `keyIso` is a base change morphism
* `S4.Def_RP_EtCupA_MEac`: S4-EtCup-A, STALK (K3, sheaf instance): `closedGen` as a base change morphism
* `S4.Def_RP_EtCupA_MEb`: S4-EtCup-A, STALK (K3, sheaf instance): the closed part of `keyIso` as a base change morphism
* `S4.Def_RP_EtCupA_MEd`: S4-EtCup-A, STALK (K3, sheaf instance): pasting of `bcS` without the identity constraints
* `S4.Def_RP_EtCupA_MF`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso`
* `S4.Def_RP_EtCupA_DC`: S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal
* `S4.Def_RP_EtCupA_Ta`: S4-EtCup-A, STALK (T): identity squares and sections of base changes
* `S4.Def_RP_EtCupA_Fa`: S4-EtCup-A, STALK (F): base change along a square with cartesian ambient scheme is an isomorphism
* `S4.Def_RP_EtCupA_Tc`: S4-EtCup-A, STALK (T): the forget map of an open compactification under base change
* `S4.Def_RP_EtCupA_Rel`: S4-EtCup-A, part 4: the relative cup pairing for relative curves with fibres in `A^1`
* `S4.Def_RP_EtCupA_Tf`: S4-EtCup-A, STALK (T): the trace of `A^1 × S ⟶ S` at a rational point
* `S4.Def_RP_EtCupA_Fc`: S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**
* `S4.Def_RP_EtCupA_Ge`: S4-EtCup-A, STALK: the consumer form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_A_CubeI =====
section

/-!
# S4-EtArith-A, part (A2-FROB, cube i): the closed face of the `bcMor`/`σ` cube

For `d : CptIso c₂ c₁`, `eB' : B₂' ≅ B₁'` with `g₂ ≫ σ_B = eB' ≫ g₁` and `d' = itCptIso d eB' hg`
(S4-EtArith-A ItSig): the closed base change `itClosedNat` (S4-EtPBC-C1) commutes with the closed halves
`trI` of the transports `extTr d`, `extTr d'`, up to the `pullCompIso'` faces of the cube:
**`cubeI`**, by `trI_hom_app` (both halves are base change cells) and C1's `paste_nested` (twice).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

variable {X₂ B₂ X₁ B₁ B₂' B₁' : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  {g₂ : B₂' ⟶ B₂} {g₁ : B₁' ⟶ B₁} (d : CptIso c₂ c₁) (eB' : B₂' ≅ B₁')
  (hg : g₂ ≫ d.eB.hom = eB'.hom ≫ g₁)

/-- `itClosedNat` is the base change cell of its pullback square, at the level of natural transformations
(an equation of `.app H` forms with different cells would make the kernel evaluate the cells). -/
theorem itClosedNat_hom {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) :
    (itClosedNat Λ c g).hom = bcCell Λ (Xs := (itCpt c g).Z) (Ys := (itCpt c g).P) (itgZ c g) (itgP c g) c.i
      (itCpt c g).i pullback.condition.symm := by
  rw [itClosedNat_eq, asIso_hom]

section Gen

end Gen

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtPBC_C2_Tow =====
section

/-! # S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)

`IsTower K gS h` for `h : Y ⟶ S`: generated by `qV K gS : P^1_S ⟶ S`, `qV K (h ≫ gS) ≫ h` and precomposition
with isomorphisms. Tower maps are proper, have Noetherian source over a Noetherian `S`, are `PBCGood` at every
`K`-rational geometric point (`IsTower.good`), are stable under base change (`IsTower.baseChange`) and under
composition of towers (`IsTower.comp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.Z3

section Def

end Def

section Good

end Good

section BC

end BC

section Shapes
variable (K : Type) [Field K]

/-- `A1.cptOver K gS` (`A^1_S ⊆ P^1_S`) is a tower Cpt. -/
theorem isTower_A1Over {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) :
    IsTower K gS (A1.cptOver K gS).fbar := IsTower.base

end Shapes

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtCupA_Sq =====
section

/-!
# S4-EtCup-A, part 6 (STALK framework): cartesian morphisms of compactifications

A **`CptSq c' c gB`** is a morphism of compactifications `c' ⟶ c` over `gB : B' ⟶ B` whose `j`- and
`i`-squares are pullback squares (the `fbar`-square only commutes). Examples: `itCpt c g ⟶ c`, a `CptIso`,
the fibre `A^1_K ⟶ A^1 × S` at a `K`-point.
* `extS q : c.ext ⋙ gP^* ≅ gX^* ⋙ c'.ext` (closed and `j_!` base change of the two pullback squares);
* **`bcS q n : c.Rshriek n ⋙ gB^* ⟶ gX^* ⋙ c'.Rshriek n`**, the base change morphism
  `bcMorSq (gP, gB, c.fbar, c'.fbar)` followed by `R^n c'.fbar_*` of `extS`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

universe u

/-- **A cartesian morphism of compactifications** `c' ⟶ c` over `gB : B' ⟶ B`. -/
structure CptSq {X' B' X B : Scheme.{u}} {f' : X' ⟶ B'} {f : X ⟶ B} (c' : Cpt f') (c : Cpt f)
    (gB : B' ⟶ B) where
  /-- the map of the sources -/
  gX : X' ⟶ X
  /-- the map of the closures -/
  gZ : c'.Z ⟶ c.Z
  /-- the map of the ambient proper schemes -/
  gP : c'.P ⟶ c.P
  /-- the `j`-square is a pullback square -/
  pbj : IsPullback gX c'.j c.j gZ
  /-- the `i`-square is a pullback square -/
  pbi : IsPullback gZ c'.i c.i gP
  /-- the `fbar`-square commutes -/
  hf : c'.fbar ≫ gB = gP ≫ c.fbar

section Abs

variable {X P B X' P' B' : Type*} [Category X] [Category P] [Category B] [Category X'] [Category P'] [Category B']
  {E : X ⥤ P} {R : P ⥤ B} {E' : X' ⥤ P'} {R' : P' ⥤ B'} {GX : X ⥤ X'} {GP : P ⥤ P'} {GB : B ⥤ B'}

/-- The component of the five-term composite `bcS`, for abstract functors, every functor in two spellings. -/
theorem bcS_app_abs (β : R ⋙ GB ⟶ GP ⋙ R') (η : E ⋙ GP ⟶ GX ⋙ E') {RE : X ⥤ B} (h1 : RE = E ⋙ R) {RE' : X' ⥤ B'}
    (h2 : RE' = E' ⋙ R') {b : RE ⋙ GB ⟶ GX ⋙ RE'} {a : RE ⋙ GB ⟶ E ⋙ (R ⋙ GB)} {a' : (GX ⋙ E') ⋙ R' ⟶ GX ⋙ RE'}
    (hb : b = a ≫ Functor.whiskerLeft E β ≫ (Functor.associator E GP R').inv ≫ Functor.whiskerRight η R' ≫ a')
    (ha : HEq a (Functor.associator E R GB).hom) (ha' : HEq a' (Functor.associator GX E' R').hom)
    (bm : ∀ M : P, GB.obj (R.obj M) ⟶ R'.obj (GP.obj M)) (hm : ∀ M, β.app M = bm M) (F : X)
    (t : (RE ⋙ GB).obj F ⟶ (GX ⋙ RE').obj F) (ht : HEq t (bm (E.obj F) ≫ R'.map (η.app F))) : b.app F = t := by
  subst h1 h2
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq ha'
  obtain rfl := eq_of_heq ht
  subst hb
  rw [← hm]
  simp

end Abs

section Nat

variable {Λ : Type u} [CommRing Λ]

/-- Naturality of EtLeray's `pullLshSq` (its inverse is the natural `lshCell`). -/
theorem pullLshSq_hom_nat {U X V W : Scheme.{u}} {f : U ⟶ X} [Etale f] {g : V ⟶ X} {a : W ⟶ U}
    {b : W ⟶ V} [Etale b] (sq : IsPullback a b f g) {F G : EtSh Λ U} (φ : F ⟶ G) :
    (pull g Λ).map ((lsh f Λ).map φ) ≫ (pullLshSq sq G).hom =
      (pullLshSq sq F).hom ≫ (lsh b Λ).map ((pull a Λ).map φ) := by
  have h := (lshCell Λ f g a b sq.w).naturality φ
  rw [← pullLshSq_inv_eq sq F, ← pullLshSq_inv_eq sq G] at h
  simp only [Functor.comp_map] at h
  rw [← cancel_epi (pullLshSq sq F).inv, Iso.inv_hom_id_assoc, ← reassoc_of% h, Iso.inv_hom_id,
    Category.comp_id]

/-- Naturality of EtLeray's `pullPushSq` (it is the natural `bcCell`). -/
theorem pullPushSq_hom_nat {Z P P' W : Scheme.{u}} {f : Z ⟶ P} [IsClosedImmersion f] {g : P' ⟶ P}
    {a : W ⟶ Z} {b : W ⟶ P'} (sq : IsPullback a b f g) {M N : EtSh Λ Z} (φ : M ⟶ N) :
    (pull g Λ).map ((push f Λ).map φ) ≫ (pullPushSq sq N).hom =
      (pullPushSq sq M).hom ≫ (push b Λ).map ((pull a Λ).map φ) := by
  rw [pullPushSq_hom_eq, pullPushSq_hom_eq]
  exact (bcCell Λ a g f b sq.w.symm).naturality φ

end Nat

namespace CptSq

variable {Λ : Type u} [CommRing Λ] {X' B' X B : Scheme.{u}} {f' : X' ⟶ B'} {f : X ⟶ B}
  {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B} (q : CptSq c' c gB)

/-- The square of the sources commutes. -/
theorem hX : f' ≫ gB = q.gX ≫ f :=
  calc f' ≫ gB = (c'.j ≫ c'.i ≫ c'.fbar) ≫ gB := by rw [c'.comm]
    _ = q.gX ≫ (c.j ≫ c.i ≫ c.fbar) := by
      simp only [Category.assoc, q.hf]
      rw [← reassoc_of% q.pbi.w, ← reassoc_of% q.pbj.w]
    _ = q.gX ≫ f := by rw [c.comm]

variable (Λ) in
/-- **The extensions under a cartesian morphism**: `gP^* c.ext ≅ c'.ext gX^*`. -/
def extS : c.ext Λ ⋙ pull q.gP Λ ≅ pull q.gX Λ ⋙ c'.ext Λ :=
  NatIso.ofComponents
    (fun F => pullPushSq q.pbi ((lsh c.j Λ).obj F) ≪≫ (push c'.i Λ).mapIso (pullLshSq q.pbj F))
    (fun {F G} φ => by
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
      rw [reassoc_of% (pullPushSq_hom_nat q.pbi ((lsh c.j Λ).map φ)), ← Functor.map_comp,
        ← Functor.map_comp, pullLshSq_hom_nat])

theorem extS_hom_app (F : EtSh Λ X) :
    (q.extS Λ).hom.app F =
      (pullPushSq q.pbi ((lsh c.j Λ).obj F)).hom ≫ (push c'.i Λ).map (pullLshSq q.pbj F).hom := rfl

variable (Λ) in
/-- **The base change morphism of a cartesian morphism of compactifications**:
`gB^* R^n c_! F ⟶ R^n c'_! (gX^* F)`. -/
def bcS (n : ℕ) : c.Rshriek Λ n ⋙ pull gB Λ ⟶ pull q.gX Λ ⋙ c'.Rshriek Λ n :=
  (Functor.associator (c.ext Λ) ((push c.fbar Λ).rightDerived n) (pull gB Λ)).hom ≫
    Functor.whiskerLeft (c.ext Λ) (bcNat (push c.fbar Λ) (push c'.fbar Λ) (pull q.gP Λ) (pull gB Λ)
      (bcCell Λ q.gP gB c.fbar c'.fbar q.hf) n) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (q.extS Λ).hom ((push c'.fbar Λ).rightDerived n) ≫
    (Functor.associator _ _ _).hom

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_SqProd =====
section

/-!
# S4-EtCup-A, part 7 (STALK framework): products and base changes of cartesian morphisms

* `isPullback_pullbackMap`: fibre products of two pullback squares over a base change `T' ⟶ T` form a
  pullback square (any category with pullbacks);
* **`CptSq.prod q q₂ : CptSq (c'.prod c₂') (c.prod c₂) gB`**;
* **`CptSq.bc q gY hY : CptSq (c'.baseChange g') (c.baseChange g) gY`** for `g' ≫ gB = gY ≫ g`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtCompact

section PbMap

universe v w

end PbMap

namespace CptSq

universe u

variable {X' B' X B : Scheme.{u}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB)

/-- The square of the closures over the bases commutes. -/
theorem hZ : (c'.i ≫ c'.fbar) ≫ gB = q.gZ ≫ c.i ≫ c.fbar := by
  rw [Category.assoc, q.hf, ← reassoc_of% q.pbi.w]

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_SqComp =====
section

/-!
# S4-EtCup-A, STALK (K2, L2): composite squares of compactifications

`CptSq.comp q₁ q₂ : CptSq c'' c (gB' ≫ gB)` for `q₁ : CptSq c' c gB`, `q₂ : CptSq c'' c' gB'` (pullback squares
pasted horizontally), and the pasting of the extension isomorphisms: `lshS_comp` (the `j_!` part, from
`lshPaste`) and `extS_comp` (`extS` of the composite square, via `bcCell_pasteV`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1

universe u

namespace CptSq

variable {Λ : Type u} [CommRing Λ] {X'' B'' X' B' X B : Scheme.{u}} {f'' : X'' ⟶ B''} {f' : X' ⟶ B'}
  {f : X ⟶ B} {c'' : Cpt f''} {c' : Cpt f'} {c : Cpt f} {gB' : B'' ⟶ B'} {gB : B' ⟶ B}
  (q₁ : CptSq c' c gB) (q₂ : CptSq c'' c' gB')

/-- **The composite square** `c'' → c' → c` over `gB' ≫ gB`. -/
def comp : CptSq c'' c (gB' ≫ gB) where
  gX := q₂.gX ≫ q₁.gX
  gZ := q₂.gZ ≫ q₁.gZ
  gP := q₂.gP ≫ q₁.gP
  pbj := q₂.pbj.paste_horiz q₁.pbj
  pbi := q₂.pbi.paste_horiz q₁.pbi
  hf := by rw [← Category.assoc, q₂.hf, Category.assoc, q₁.hf, Category.assoc]

theorem comp_gX : (q₁.comp q₂).gX = q₂.gX ≫ q₁.gX := rfl
theorem comp_gZ : (q₁.comp q₂).gZ = q₂.gZ ≫ q₁.gZ := rfl
theorem comp_gP : (q₁.comp q₂).gP = q₂.gP ≫ q₁.gP := rfl

/-- **The `j_!` cells paste** (`pullLshSq` of the composite `j`-square). -/
theorem lshS_comp (F : EtSh Λ X) :
    (pullCompIso' Λ q₂.gZ q₁.gZ (q₁.comp q₂).gZ rfl).hom.app ((lsh c.j Λ).obj F) ≫
      (pull q₂.gZ Λ).map (pullLshSq q₁.pbj F).hom ≫ (pullLshSq q₂.pbj ((pull q₁.gX Λ).obj F)).hom =
    (pullLshSq (q₁.comp q₂).pbj F).hom ≫
      (lsh c''.j Λ).map ((pullCompIso' Λ q₂.gX q₁.gX (q₁.comp q₂).gX rfl).hom.app F) := by
  have L := lshPaste (Λ := Λ) c.j c'.j c''.j q₁.gX q₁.gZ q₁.pbj.w q₂.gX q₂.gZ q₂.pbj.w
    (q₁.comp q₂).gX (q₁.comp q₂).gZ rfl rfl (q₁.comp q₂).pbj.w F
  rw [← pullLshSq_inv_eq q₂.pbj, ← pullLshSq_inv_eq q₁.pbj, ← pullLshSq_inv_eq (q₁.comp q₂).pbj] at L
  rw [← cancel_epi (pullLshSq (q₁.comp q₂).pbj F).inv, Iso.inv_hom_id_assoc, ← reassoc_of% L]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtArith_P_H0Lsh =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)

* `isIso_lshPullAdj_unit`; **`lshStk j t F : F_t ≅ (j_! F)_(t ≫ j)`** (the stalk of the unit, then `pullStalkIso`);
* `unit_lshCell`: the unit form of the mate identity `mate_lshCell`; `sqQ_flip`: the two orientations of `sqQ`;
* **`stalkTr_lshCell`** (IIIb): for `w : a ≫ j = j' ≫ b` (open immersions `j`, `j'`) and geometric points `t₂ ⟶ t₁`,
  `lshStk` followed by the stalk transport along `b` equals the stalk transport along `a`, `lshStk` and the stalk of
  `lshCell`; **`stalkTr_lshIso`**: the same for an iso `e` with `e.inv = lshCell` (`trJ`), with `e.hom`;
* **`extStk c t F : F_t ≅ (c.ext F)_(t ≫ j ≫ i)`** and **`stalkTr_extTr`** (IIIc): for `d : CptIso c₂ c₁` and
  geometric points `t₂ ⟶ t₁` over `d.eX`, `extStk` followed by the stalk transport along `d.eP` and the stalk of
  `extTr d` equals the stalk transport along `d.eX` followed by `extStk` (from IIIa `stalkTr_bcCell` and IIIb).

The concrete equations are instances of small generic category lemmas (`unit_mate_gen`, `flip_gen`, `key_gen`,
`chase_gen`, `tail_gen`): the kernel then only checks instantiations (a mismatch such as `F` against `(𝟭 _).obj F`
under `NatTrans.app` of a unit makes it unfold the whole adjunction).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Gen

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- `unit_mateEquiv` with the components at `c`, `G.obj c` (not `(𝟭 _).obj c`). -/
theorem unit_mate_gen {C : Type u₁} {D : Type u₂} {E : Type u₃} {F' : Type u₄} [Category.{v₁} C]
    [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F'] {G : C ⥤ E} {H : D ⥤ F'} {L₁ : C ⥤ D} {R₁ : D ⥤ C}
    {L₂ : E ⥤ F'} {R₂ : F' ⥤ E} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : G ⋙ L₂ ⟶ L₁ ⋙ H) (c : C) :
    G.map (adj₁.unit.app c) ≫ (mateEquiv adj₁ adj₂ α).app (L₁.obj c) =
      adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) :=
  unit_mateEquiv adj₁ adj₂ α c

theorem flip_gen {𝒞 : Type u₁} [Category.{v₁} 𝒞] {M N X Y : 𝒞} (p1 : M ≅ X) (c : M ≅ N) (c' : N ≅ M)
    (p2 : N ≅ Y) (he : c'.inv = c.hom) : (p1.symm ≪≫ c ≪≫ p2).hom = (p2.symm ≪≫ c' ≪≫ p1).inv := by
  simp [he]

end Gen

section Lsh

variable {Λ : Type u} [CommRing Λ]

instance isIso_lshPullAdj_unit {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (F : EtSh Λ U) :
    IsIso ((lshPullAdj j Λ).unit.app F) := by
  have : (lshPullAdj j Λ).unit.app F =
      (lshAdj j Λ).unit.app F ≫ (pullIsoRes j Λ).inv.app ((lsh j Λ).obj F) := by
    simp [lshPullAdj]
  rw [this]
  infer_instance

theorem pullCongr_symm_inv {A B : Scheme.{u}} {f f' : A ⟶ B} (h : f = f') :
    (pullCongr Λ h.symm).inv = (pullCongr Λ h).hom :=
  rfl

variable {U X U' X' : Scheme.{u}} (j : U ⟶ X) (b : X' ⟶ X) (a : U' ⟶ U) (j' : U' ⟶ X')
  [IsOpenImmersion j] [IsOpenImmersion j'] (w : a ≫ j = j' ≫ b)

theorem unit_lshCell (F : EtSh Λ U) :
    (pull a Λ).map ((lshPullAdj j Λ).unit.app F) ≫ (Mate.sqQ (Λ := Λ) j' j b a w).hom.app ((lsh j Λ).obj F) =
      (lshPullAdj j' Λ).unit.app ((pull a Λ).obj F) ≫ (pull j' Λ).map ((lshCell Λ j b a j' w).app F) := by
  rw [← mate_lshCell j b a j' w]
  exact unit_mate_gen (lshPullAdj j Λ) (lshPullAdj j' Λ) (lshCell Λ j b a j' w) F

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
theorem sqQ_flip_nt : (Mate.sqQ (Λ := Λ) j' j b a w).hom = (Mate.sqQ (Λ := Λ) a b j j' w.symm).inv :=
  flip_gen (pullCompIso Λ a j) (pullCongr Λ w) (pullCongr Λ w.symm) (pullCompIso Λ j' b) (pullCongr_symm_inv w)

end Lsh

section Ext

end Ext

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtPBC_C4_ResProj =====
section

/-!
# S4-EtPBC-C4, part 18: the `res`-form projection cell vs base change (F2 of the bcMor compatibility)

`nuMap j N B : res_j B ⊗ j^*N ⟶ res_j (B ⊗ N)` (natural in `B`, `nuMap_natural`), the formula
`pushResBC_hom_eq` for `pushResBC` through `bcCell`, and `resProj`: for `j` etale and any `ι`, the projection
cells of `ι` and of `fst j ι` are compatible with `pushResBC j ι` (the `lsh`-free core of `lamBC`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact.PushBC

universe u

variable {Λ : Type u} [CommRing Λ]

theorem inv_pullTensMap_nat {X Y : Scheme.{u}} (f : X ⟶ Y) {A A' : EtSh Λ Y} (ψ : A ⟶ A')
    (N : EtSh Λ Y) :
    ((pull f Λ).map ψ ▷ (pull f Λ).obj N) ≫ inv (pullTensMap Λ f A' N) =
      inv (pullTensMap Λ f A N) ≫ (pull f Λ).map (ψ ▷ N) := by
  rw [IsIso.comp_inv_eq, Category.assoc, pullTensMap_natural_left, IsIso.inv_hom_id_assoc]

section Nu

end Nu

section Sq

end Sq

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtCupA_KLam =====
section

/-!
# S4-EtCup-A, STALK (K1a): `lam` commutes with the extension-by-zero cell of any square

For a commutative square `a ≫ j = j' ≫ b` of schemes with `j`, `j'` open immersions:
* `lam_flat`: the transpose of `lam j F N : j_!(F ⊗ j^*N) ⟶ j_!F ⊗ N` along `j_! ⊣ j^*` is
  `(η_F ▷ j^*N) ≫ (pullTensMap j)⁻¹`;
* **`lamCell`**: `lam` is compatible with `lshCell j b a j' w : j'_! a^* ⟶ b^* j_!` (EtArith), the general-square
  form of C4's `lamBC` (which uses the canonical pullback and `lshPullBC`). Proof: transpose along `j'_! ⊣ j'^*`,
  then `unit_lshCell` twice, naturality of `sqQ` and `pullTensMap`, and C4's `pullTensMap_sqQ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ : Type u} [CommRing Λ]

theorem lam_flat {X Z : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j] (F : EtSh Λ X) (N : EtSh Λ Z) :
    (lshPullAdj j Λ).homEquiv _ _ (lam j F N) =
      ((lshPullAdj j Λ).unit.app F ▷ (pull j Λ).obj N) ≫ inv (pullTensMap Λ j ((lsh j Λ).obj F) N) := by
  have hu : ∀ Y : EtSh Λ X,
      (lshPullAdj j Λ).unit.app Y = (lshAdj j Λ).unit.app Y ≫ (pullIsoRes j Λ).inv.app _ := by
    intro Y
    simp [lshPullAdj, Adjunction.ofNatIsoRight]
  rw [Adjunction.homEquiv_unit, hu (F ⊗ (pull j Λ).obj N), Category.assoc,
    ← (pullIsoRes j Λ).inv.naturality (lam j F N), ← Category.assoc, unit_lam, lamMap, hu F]
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

variable {U X U' X' : Scheme.{u}} (j : U ⟶ X) (b : X' ⟶ X) (a : U' ⟶ U) (j' : U' ⟶ X')
  [IsOpenImmersion j] [IsOpenImmersion j'] (w : a ≫ j = j' ≫ b)

/-- **`lam` commutes with `lshCell`** (general commutative square, open immersions `j`, `j'`). -/
theorem lamCell (F : EtSh Λ U) (N : EtSh Λ X) :
    (lsh j' Λ).map (pullTensMap Λ a F ((pull j Λ).obj N) ≫
        ((pull a Λ).obj F ◁ (Mate.sqQ (Λ := Λ) j' j b a w).hom.app N)) ≫
      lam j' ((pull a Λ).obj F) ((pull b Λ).obj N) ≫
      ((lshCell Λ j b a j' w).app F ▷ (pull b Λ).obj N) =
    (lshCell Λ j b a j' w).app (F ⊗ (pull j Λ).obj N) ≫ (pull b Λ).map (lam j F N) ≫
      pullTensMap Λ b ((lsh j Λ).obj F) N := by
  apply ((lshPullAdj j' Λ).homEquiv _ _).injective
  have hU1 := unit_lshCell (Λ := Λ) j b a j' w F
  have hL : (lshPullAdj j Λ).unit.app (F ⊗ (pull j Λ).obj N) ≫ (pull j Λ).map (lam j F N) =
      ((lshPullAdj j Λ).unit.app F ▷ (pull j Λ).obj N) ≫ inv (pullTensMap Λ j ((lsh j Λ).obj F) N) := by
    rw [← lam_flat, Adjunction.homEquiv_unit]
  have hN1 := (Mate.sqQ (Λ := Λ) j' j b a w).hom.naturality (lam j F N)
  have hS := pullTensMap_sqQ (Λ := Λ) j' j b a w ((lsh j Λ).obj F) N
  have hN2 := pullTensMap_natural_left (Λ := Λ) a ((lshPullAdj j Λ).unit.app F) ((pull j Λ).obj N)
  have hN3 := inv_pullTensMap_nat (Λ := Λ) j' ((lshCell Λ j b a j' w).app F) ((pull b Λ).obj N)
  simp only [Functor.comp_map] at hN1
  conv_lhs => rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  erw [lam_flat]
  conv_rhs => rw [Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp, ← Category.assoc,
    ← unit_lshCell (Λ := Λ) j b a j' w]
  have hiso : IsIso (pullTensMap Λ j' ((pull b Λ).obj ((lsh j Λ).obj F)) ((pull b Λ).obj N)) :=
    isIso_pullTensMap Λ j' _ _
  have hm : Mono (pullTensMap Λ j' ((pull b Λ).obj ((lsh j Λ).obj F)) ((pull b Λ).obj N)) :=
    IsIso.mono_of_iso _
  rw [← cancel_mono (pullTensMap Λ j' ((pull b Λ).obj ((lsh j Λ).obj F)) ((pull b Λ).obj N))]
  simp only [Category.assoc]
  conv_lhs => rw [← reassoc_of% hN3, IsIso.inv_hom_id, Category.comp_id, ← comp_whiskerRight, ← hU1,
    comp_whiskerRight]
  erw [whisker_exchange_assoc]
  erw [← tensorHom_def']
  conv_rhs => rw [← reassoc_of% hN1, hS, ← Functor.map_comp_assoc, hL, Functor.map_comp, Category.assoc,
    ← Functor.map_comp_assoc (pull a Λ) (inv (pullTensMap Λ j ((lsh j Λ).obj F) N)), IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hN2]
  try rfl

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_KKapA =====
section

/-!
# S4-EtCup-A, STALK (K1b, part A): the tensor factor of `kappaIso` under a `CptSq`

For `q : CptSq c' c gB` (the `CptSq` form of C4's `KapBCA`/`KapBCB`, which treat `itCpt c g`):
* `lamCell_inv`: `lamCell` with `lam`, `lam'` and the `lshCell`s inverted;
* `tIsoS q L : gZ^* i^* fbar^* L ≅ i'^* fbar'^* gB^* L`, `bcTensIsoS q L : gX^* f^* L ≅ f'^* gB^* L`,
  `bcTensS q F L : gX^*(F ⊗ f^*L) ⟶ gX^*F ⊗ f'^*(gB^*L)`, with `bcTensIsoS_spec`;
* `kapSq_inner`, **`kapSq_core`**: the base change of `lam⁻¹ ≫ j_!(F ◁ kappaE)` on `c'.Z`, through
  `pullLshSq q.pbj` (the `j`-part of `extS`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

section Gen

variable {U X U' X' : Scheme.{u}} (j : U ⟶ X) (b : X' ⟶ X) (a : U' ⟶ U) (j' : U' ⟶ X')
  [IsOpenImmersion j] [IsOpenImmersion j'] (w : a ≫ j = j' ≫ b)

/-- `lamCell` with both `lam`s and both `lshCell`s inverted. -/
theorem lamCell_inv (F : EtSh Λ U) (N : EtSh Λ X) [IsIso (lam j F N)]
    [IsIso (lam j' ((pull a Λ).obj F) ((pull b Λ).obj N))] [IsIso ((lshCell Λ j b a j' w).app F)]
    [IsIso ((lshCell Λ j b a j' w).app (F ⊗ (pull j Λ).obj N))] :
    pullTensMap Λ b ((lsh j Λ).obj F) N ≫ (inv ((lshCell Λ j b a j' w).app F) ▷ (pull b Λ).obj N) ≫
        inv (lam j' ((pull a Λ).obj F) ((pull b Λ).obj N)) =
      (pull b Λ).map (inv (lam j F N)) ≫ inv ((lshCell Λ j b a j' w).app (F ⊗ (pull j Λ).obj N)) ≫
        (lsh j' Λ).map (pullTensMap Λ a F ((pull j Λ).obj N) ≫
          ((pull a Λ).obj F ◁ (Mate.sqQ (Λ := Λ) j' j b a w).hom.app N)) := by
  have h := lamCell (Λ := Λ) j b a j' w F N
  rw [Functor.map_inv, IsIso.eq_inv_comp, IsIso.eq_inv_comp, ← reassoc_of% h,
    ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp, IsIso.hom_inv_id,
    Category.comp_id]

end Gen

namespace CptSq

variable {X' B' X B : Scheme.{u}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB)

variable (Λ) in
/-- `gZ^* i^* fbar^* L ≅ i'^* fbar'^* gB^* L` (the `i`- and `fbar`-squares of `q`). -/
def tIsoS (L : EtSh Λ B) :
    (pull q.gZ Λ).obj ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)) ≅
      (pull c'.i Λ).obj ((pull c'.fbar Λ).obj ((pull gB Λ).obj L)) :=
  (Mate.sqQ q.gZ q.gP c.i c'.i q.pbi.w.symm).symm.app ((pull c.fbar Λ).obj L) ≪≫
    (pull c'.i Λ).mapIso ((Mate.sqQ q.gP gB c.fbar c'.fbar q.hf).symm.app L)

variable (Λ) in
/-- **`gX^* f^* L ≅ f'^* gB^* L`**, through `kappaE` of `c` and of `c'`. -/
def bcTensIsoS (L : EtSh Λ B) : (pull q.gX Λ).obj ((pull f Λ).obj L) ≅ (pull f' Λ).obj ((pull gB Λ).obj L) :=
  (pull q.gX Λ).mapIso (kappaE Λ c L).symm ≪≫
    (Mate.sqQ c'.j c.j q.gZ q.gX q.pbj.w).app ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)) ≪≫
    (pull c'.j Λ).mapIso (tIsoS Λ q L) ≪≫ kappaE Λ c' ((pull gB Λ).obj L)

variable (Λ) in
/-- **The base change of the tensor factor**: `gX^*(F ⊗ f^*L) ⟶ gX^*F ⊗ f'^*(gB^*L)`. -/
def bcTensS (F : EtSh Λ X) (L : EtSh Λ B) :
    (pull q.gX Λ).obj (F ⊗ (pull f Λ).obj L) ⟶ (pull q.gX Λ).obj F ⊗ (pull f' Λ).obj ((pull gB Λ).obj L) :=
  pullTensMap Λ q.gX F ((pull f Λ).obj L) ≫ ((pull q.gX Λ).obj F ◁ (bcTensIsoS Λ q L).hom)

theorem bcTensS_eq (F : EtSh Λ X) (L : EtSh Λ B) : bcTensS Λ q F L =
    pullTensMap Λ q.gX F ((pull f Λ).obj L) ≫ ((pull q.gX Λ).obj F ◁ (bcTensIsoS Λ q L).hom) := rfl

theorem bcTensIsoS_spec (L : EtSh Λ B) :
    (pull q.gX Λ).map (kappaE Λ c L).hom ≫ (bcTensIsoS Λ q L).hom =
      ((Mate.sqQ c'.j c.j q.gZ q.gX q.pbj.w).app ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))).hom ≫
        ((pull c'.j Λ).mapIso (tIsoS Λ q L)).hom ≫ (kappaE Λ c' ((pull gB Λ).obj L)).hom := by
  rw [bcTensIsoS, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The part of the `j`-square identity under `j'_!`. -/
theorem kapSq_inner (F : EtSh Λ X) (L : EtSh Λ B) :
    pullTensMap Λ q.gX F ((pull c.j Λ).obj ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))) ≫
      ((pull q.gX Λ).obj F ◁
        (Mate.sqQ c'.j c.j q.gZ q.gX q.pbj.w).hom.app ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))) ≫
      ((pull q.gX Λ).obj F ◁ (pull c'.j Λ).map (tIsoS Λ q L).hom) ≫
      ((pull q.gX Λ).obj F ◁ (kappaE Λ c' ((pull gB Λ).obj L)).hom) =
    (pull q.gX Λ).map (F ◁ (kappaE Λ c L).hom) ≫ bcTensS Λ q F L := by
  rw [bcTensS_eq, reassoc_of% (pullTensMap_natural_right (Λ := Λ) (f := q.gX) F (kappaE Λ c L).hom)]
  simp only [← MonoidalCategory.whiskerLeft_comp]
  rw [bcTensIsoS_spec, Iso.app_hom, Functor.mapIso_hom]

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtArith_A_CubeJ =====
section

/-!
# S4-EtArith-A, part (A2-FROB, cube j): the open face of the `bcMor`/`σ` cube

For `d : CptIso c₂ c₁`, `eB' : B₂' ≅ B₁'` with `g₂ ≫ σ_B = eB' ≫ g₁` and `d' = itCptIso d eB' hg`:
the extension-by-zero base change `lshPullBC` commutes with the lsh halves `trJ` of the transports
`extTr d`, `extTr d'`, up to the `pullCompIso'` faces of the cube: **`cubeJ`**. The inverses of all four
isomorphisms are `lshCell`s (`lshPullBC_inv_eq`, `trJ_inv_eq`), so this is `cubeJ_gen` inverted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

section Gen

end Gen

variable {X₂ B₂ X₁ B₁ B₂' B₁' : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  {g₂ : B₂' ⟶ B₂} {g₁ : B₁' ⟶ B₁} (d : CptIso c₂ c₁) (eB' : B₂' ≅ B₁')
  (hg : g₂ ≫ d.eB.hom = eB'.hom ≫ g₁)

/-- `lshPullBC` of the iterated compactification is the `lshCell` of its square, written with the names
`itgX`, `(itCpt c g).j` (an equation of natural transformations: cheap for the kernel). -/
theorem lshPullBC_inv_it {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) :
    (lshPullBC Λ c.j (itgZ c g)).inv =
      lshCell Λ c.j (itgZ c g) (itgX c g) (itCpt c g).j pullback.condition :=
  lshPullBC_inv_eq c.j (itgZ c g)

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ExtCube =====
section

/-!
# S4-EtArith-A, part (A2-FROB, ext cube): the extension base change commutes with the transports

For `d : CptIso c₂ c₁`, `eB' : B₂' ≅ B₁'` with `g₂ ≫ σ_B = eB' ≫ g₁` and `d' = itCptIso d eB' hg`
(S4-EtArith-A ItSig): the base change `itExtNat` of `c.ext = j_! ⋙ i_*` (S4-EtPBC-C1) commutes with the
transports `extTr d`, `extTr d'` (S4-EtPBC-C1 CptTr), up to the `pullCompIso'` faces of the cube:
**`extCube`**. It is the closed face `cubeI` plus the open face `cubeJ`, joined by the naturality of
`trI d'` and of `itClosedNat c₂ g₂`; the chase is the pure-category lemma `extCube_chase`.

Kernel note: the fourteen big isos are abstracted by `obtain ⟨T, hT⟩ : ∃ T, T = _ := ⟨_, rfl⟩` and
`rw [← hT]`, so the kernel checks the chase with free variables (`generalize` would not do: its redex
`?m e` is beta-reduced by `instantiateMVars`, which puts the concrete isos back).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

section Chase

variable {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]

/-- `assoc ≪≫ whiskerLeft α ≪≫ assoc⁻¹ ≪≫ whiskerRight β ≪≫ assoc` at an object (all functors variables). -/
theorem ec_assocPaste_hom_app {C₅ C₆ : Type*} [Category C₅] [Category C₆]
    (A : C₁ ⥤ C₂) (B : C₂ ⥤ C₃) (H : C₃ ⥤ C₄) (K : C₂ ⥤ C₅) (M : C₅ ⥤ C₄) (N : C₁ ⥤ C₆)
    (Q : C₆ ⥤ C₅) (α : B ⋙ H ≅ K ⋙ M) (β : A ⋙ K ≅ N ⋙ Q) (x : C₁) :
    (Functor.associator A B H ≪≫ Functor.isoWhiskerLeft A α ≪≫ (Functor.associator A K M).symm ≪≫
      Functor.isoWhiskerRight β M ≪≫ Functor.associator N Q M).hom.app x =
      α.hom.app (A.obj x) ≫ M.map (β.hom.app x) := by
  simp

end Chase

variable {Λ : Type u} [CommRing Λ]

/-- `itExtNat` unfolded (`rfl` with the definition's own text: kernel-cheap). -/
theorem itExtNat_eq_ec {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) :
    itExtNat Λ c g = (Functor.associator (lsh c.j Λ) (push c.i Λ) (pull (itgP c g) Λ) ≪≫
      Functor.isoWhiskerLeft (lsh c.j Λ) (itClosedNat Λ c g) ≪≫
      (Functor.associator (lsh c.j Λ) (pull (itgZ c g) Λ) (push (itCpt c g).i Λ)).symm ≪≫
      Functor.isoWhiskerRight (lshPullBC Λ c.j (itgZ c g)) (push (itCpt c g).i Λ) ≪≫
      Functor.associator (pull (pullback.fst c.j (itgZ c g)) Λ) (lsh (pullback.snd c.j (itgZ c g)) Λ)
        (push (itCpt c g).i Λ)) := rfl

/-- `itExtNat` at an object: the closed base change, then `i'_*` of the open one. -/
theorem itExtNat_hom_ec {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) (F : EtSh Λ X) :
    (itExtNat Λ c g).hom.app F =
      (itClosedNat Λ c g).hom.app ((lsh c.j Λ).obj F) ≫
        (push (itCpt c g).i Λ).map ((lshPullBC Λ c.j (itgZ c g)).hom.app F) := by
  rw [itExtNat_eq_ec, ec_assocPaste_hom_app]

/-- `c.ext = j_! ⋙ i_*` on morphisms. -/
theorem ext_map_ec {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) {F G : EtSh Λ X} (m : F ⟶ G) :
    (c.ext Λ).map m = (push c.i Λ).map ((lsh c.j Λ).map m) := rfl

/-- `pullCompIso'` along `itgZ c g` with the source written `(itCpt c g).Z` (iso-level `rfl`). -/
theorem pci_itZ_eq {X B B' C : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B) (e : c.Z ⟶ C) :
    pullCompIso' Λ (itgZ c g) e (itgZ c g ≫ e) rfl =
      pullCompIso' Λ (A := (itCpt c g).Z) (itgZ c g) e (itgZ c g ≫ e) rfl := rfl

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtCupA_SqCan =====
section

/-!
# S4-EtCup-A, STALK (K2, L5): the canonical cartesian squares (iterated and base change)

* `CptSq.ofIt c g : CptSq (itCpt c g) c g` (the iterated base change): `extS = itExtNat`, `bcS = bcMor`;
* `CptSq.ofBC c g : CptSq (c.baseChange g) c g` (the base change of `Def_RP_EtCompact_BC`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C2
  RamanujanPetersson.EtPBC.C4

universe u

namespace CptSq

section It

variable {Λ : Type u} [CommRing Λ] {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B)

/-- **The iterated base change square** `itCpt c g ⟶ c` over `g`. -/
def ofIt : CptSq (itCpt c g) c g where
  gX := itgX c g
  gZ := itgZ c g
  gP := itgP c g
  pbj := IsPullback.of_hasPullback c.j (itgZ c g)
  pbi := IsPullback.of_hasPullback c.i (itgP c g)
  hf := pullback.condition.symm

/- KERNEL RULE s11: never let the kernel compare `α.app X` with `β.app X` for syntactically different `α`, `β`
(it whnf's the projection's structure first: > 35 s for two `bcCell`s differing only in proof terms). Prove
`α = β` at the natural-transformation level (`rfl`, same head: arguments first, fast) and chain with
`NatTrans.congr_app`, keeping every junction syntactically identical. -/
theorem ofIt_bcCell :
    bcCell Λ (ofIt c g).gZ (ofIt c g).gP c.i (itCpt c g).i (ofIt c g).pbi.w.symm =
      bcCell Λ (Xs := (itCpt c g).Z) (Ys := (itCpt c g).P) (itgZ c g) (itgP c g) c.i (itCpt c g).i
        pullback.condition.symm := rfl

theorem ofIt_pp (M : EtSh Λ c.Z) :
    (pullPushSq (ofIt c g).pbi M).hom = (itClosedNat Λ c g).hom.app M :=
  (pullPushSq_hom_eq _ M).trans ((NatTrans.congr_app (ofIt_bcCell c g) M).trans
    (NatTrans.congr_app (itClosedNat_hom (Λ := Λ) c g).symm M))

theorem ofIt_lshCell :
    lshCell Λ c.j (ofIt c g).gZ (ofIt c g).gX (itCpt c g).j (ofIt c g).pbj.w =
      (lshPullBC Λ c.j (itgZ c g)).inv := by
  refine Eq.trans ?_ (lshPullBC_inv_it (Λ := Λ) c g).symm
  rfl

theorem ofIt_lsh (F : EtSh Λ X) :
    (pullLshSq (ofIt c g).pbj F).hom = (lshPullBC Λ c.j (itgZ c g)).hom.app F :=
  (Iso.inv_eq_inv (pullLshSq (ofIt c g).pbj F) ((lshPullBC Λ c.j (itgZ c g)).app F)).1
    ((pullLshSq_inv_eq _ F).trans (NatTrans.congr_app (ofIt_lshCell c g) F))

theorem ofIt_extS (F : EtSh Λ X) : ((ofIt c g).extS Λ).hom.app F = (itExtNat Λ c g).hom.app F := by
  rw [extS_hom_app, itExtNat_hom_ec, ofIt_lsh, ofIt_pp]

end It

section BC

variable {X B B' : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : B' ⟶ B)

/-- **The base change square** `c.baseChange g ⟶ c` over `g`. -/
def ofBC : CptSq (c.baseChange g) c g where
  gX := pullback.fst f g
  gZ := pullback.fst (c.i ≫ c.fbar) g
  gP := pullback.fst c.fbar g
  pbj := isPb_Xc c g
  pbi := isPb_Zc c g
  hf := pullback.condition.symm

theorem ofBC_gX : (ofBC c g).gX = pullback.fst f g := rfl
theorem ofBC_gZ : (ofBC c g).gZ = pullback.fst (c.i ≫ c.fbar) g := rfl
theorem ofBC_gP : (ofBC c g).gP = pullback.fst c.fbar g := rfl

end BC

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_SqCanI =====
section

/-!
# S4-EtCup-A, STALK (K2, L6): the cartesian square of a `CptIso`

`CptSq.ofIso d : CptSq c₂ c₁ d.eB.hom`: `extS = extTr` (`ofIso_extS`), `bcS = cptNatTr` (`ofIso_bcS`).
(KERNEL RULE s11: see `Def_RP_EtCupA_SqCan`.)
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC

universe u

namespace CptSq

section Iso

variable {Λ : Type u} [CommRing Λ] {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂}
  {c₁ : Cpt f₁} (d : CptIso c₂ c₁)

/-- **The square of an isomorphism of compactifications.** -/
def ofIso : CptSq c₂ c₁ d.eB.hom where
  gX := d.eX.hom
  gZ := d.eZ.hom
  gP := d.eP.hom
  pbj := IsPullback.of_horiz_isIso ⟨d.hj.symm⟩
  pbi := IsPullback.of_horiz_isIso ⟨d.hi.symm⟩
  hf := d.hf

theorem ofIso_bcCell :
    bcCell Λ (ofIso d).gZ (ofIso d).gP c₁.i c₂.i (ofIso d).pbi.w.symm =
      bcCell Λ d.eZ.hom d.eP.hom c₁.i c₂.i d.hi := rfl

theorem ofIso_pp (M : EtSh Λ c₁.Z) : (pullPushSq (ofIso d).pbi M).hom = (trI Λ d).hom.app M :=
  (pullPushSq_hom_eq _ M).trans ((NatTrans.congr_app (ofIso_bcCell d) M).trans (trI_hom_app d M).symm)

theorem ofIso_lshCell :
    lshCell Λ c₁.j (ofIso d).gZ (ofIso d).gX c₂.j (ofIso d).pbj.w = (trJ Λ d).inv := by
  refine Eq.trans ?_ (trJ_inv_eq (Λ := Λ) d).symm
  rfl

theorem ofIso_lsh (F : EtSh Λ X₁) : (pullLshSq (ofIso d).pbj F).hom = (trJ Λ d).hom.app F :=
  (Iso.inv_eq_inv (pullLshSq (ofIso d).pbj F) ((trJ Λ d).app F)).1
    ((pullLshSq_inv_eq _ F).trans (NatTrans.congr_app (ofIso_lshCell d) F))

theorem ofIso_extS (F : EtSh Λ X₁) : ((ofIso d).extS Λ).hom.app F = (extTr d Λ).hom.app F := by
  rw [extS_hom_app, extTr_hom_app, ofIso_lsh, ofIso_pp]

end Iso

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_CmpD =====
section

/-!
# S4-EtCup-A: `cmp`, composition with a regular head

`CategoryStruct.comp` is a projection (kernel hint `abbrev`), so the kernel unfolds it BEFORE a definition
`foo := a ≫ b` when it checks `foo = a ≫ b := rfl`, and then compares the unfolded composition of a concrete category
(47-100 s for étale sheaves). With `foo := cmp a b` the check is `foo = cmp a b` (one delta step) plus `cmp_eq`.
-/

set_option autoImplicit false

open CategoryTheory

namespace RamanujanPetersson.EtCupA

universe v u

/-- Composition, as a regular definition. -/
def cmp {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z := f ≫ g

theorem cmp_eq {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : cmp f g = f ≫ g := rfl

end RamanujanPetersson.EtCupA


end

-- ===== S4.Def_RP_EtCupA_MHe =====
section

/-!
# S4-EtCup-A, STALK (K3): `bcS` in terms of `bcF`

* `Rsh_obj`: the object equation of `Rshriek`;
* **`bcS_tail`**: `bcS` followed by a map of coefficients is the class-calculus morphism `bcF` (HEq: each side in its own
  spelling of the objects, so that later uses need no object comparison).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

/-- Algebra of `bcS_tail` (one name for each spelling of an object). -/
theorem tail_heq {C D : Type*} [Category C] [Category D] (R : C ⥤ D) {A0 A1 A2 X0 Y0 Z0 A : D} {C0 C1 C2 E0 E1 : C}
    (b : A0 ⟶ A1) (m : A1 ⟶ A2) (a0 : X0 ⟶ Y0) (r0 : Y0 ⟶ Z0) (a : A ⟶ R.obj C0) (e0 : E0 ⟶ E1) (e : C0 ⟶ C1)
    (w : C1 ⟶ C2) (hX : X0 = A0) (hZ : Z0 = A1) (hA : A = A0) (hY : Y0 = R.obj C0) (hE0 : E0 = C0) (hE1 : E1 = C1)
    (h1 : A1 = R.obj C1) (h2 : A2 = R.obj C2) (hb : HEq b (a0 ≫ r0)) (ha : HEq a0 a) (hr : HEq r0 (R.map e0))
    (he : HEq e0 e) (hm : HEq m (R.map w)) : HEq (b ≫ m) (a ≫ R.map (e ≫ w)) := by
  subst hX hA hE0 hE1 hZ hY h2
  subst h1
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hm
  refine heq_of_eq ?_
  rw [R.map_comp, Category.assoc]

variable {Λ : Type} [CommRing Λ]

variable {X' B' X B : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB)

/-- `extS` followed by a map of the coefficients. -/
def extT (F : EtSh Λ X) {F' : EtSh Λ X'} (v : (pull q.gX Λ).obj F ⟶ F') :
    (pull q.gP Λ).obj ((c.ext Λ).obj F) ⟶ (c'.ext Λ).obj F' :=
  (cmp (X := (pull q.gP Λ).obj ((c.ext Λ).obj F)) (Y := (c'.ext Λ).obj ((pull q.gX Λ).obj F))
    ((q.extS Λ).hom.app F) ((c'.ext Λ).map v) :)

section ExtW

variable {X' X Z' Z P' P : Scheme.{0}} (gX : X' ⟶ X) (gZ : Z' ⟶ Z) (gP : P' ⟶ P)
  (j : X ⟶ Z) [Etale j] (i : Z ⟶ P) [IsClosedImmersion i]
  (j' : X' ⟶ Z') [Etale j'] (i' : Z' ⟶ P') [IsClosedImmersion i']
  (sqj : IsPullback gX j' j gZ) (sqi : IsPullback gZ i' i gP)

/-- `extT` in unbundled variables (regular definition, KERNEL RULE s16). -/
def extW (F : EtSh Λ X) {F' : EtSh Λ X'} (v : (pull gX Λ).obj F ⟶ F') :
    (pull gP Λ).obj ((push i Λ).obj ((lsh j Λ).obj F)) ⟶ (push i' Λ).obj ((lsh j' Λ).obj F') :=
  (cmp (cmp (pullPushSq sqi ((lsh j Λ).obj F)).hom ((push i' Λ).map (pullLshSq sqj F).hom))
    ((push i' Λ).map ((lsh j' Λ).map v)) :)

end ExtW

theorem extT_extW (F : EtSh Λ X) {F' : EtSh Λ X'} (v : (pull q.gX Λ).obj F ⟶ F') :
    extT q F v = extW q.gX q.gZ q.gP c.j c.i c'.j c'.i q.pbj q.pbi F v := rfl

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MC =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): restriction of `c.ext G` to the open part

* `tauE c e he G : e^*(c.ext G) ⟶ j^* j_! G` for `e = c.j ≫ c.i`, natural (`tauE_nat`);
* `tauE_inj`: a map from an object in the image of `c.ext` into `c.ext G` is determined by its restriction;
* **`extS_tau`**: `extS` restricts to the identity constraint.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

/-- A map into `i_* N` from an object of the image of `i_* j_!` is determined by its restriction (generic). -/
theorem res_inj_gen {A B C : Type*} [Category A] [Category B] [Category C] {iL : A ⥤ B} {iR : B ⥤ A}
    (ai : iL ⊣ iR) {jL : C ⥤ B} {jR : B ⥤ C} (aj : jL ⊣ jR) {G : C} {K : A} (φ : iR.obj (jL.obj G) ≅ K)
    [IsIso (ai.counit.app (jL.obj G))] {N : B} (u v : K ⟶ iR.obj N)
    (h : jR.map (iL.map u ≫ ai.counit.app N) = jR.map (iL.map v ≫ ai.counit.app N)) : u = v := by
  apply (ai.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, ← cancel_epi (iL.map φ.hom),
    ← cancel_epi (inv (ai.counit.app (jL.obj G)))]
  apply (aj.homEquiv _ _).injective
  have key : ∀ t : iL.obj K ⟶ N, jR.map (inv (ai.counit.app (jL.obj G)) ≫ iL.map φ.hom ≫ t) =
      jR.map (inv (ai.counit.app (jL.obj G))) ≫ jR.map (iL.map φ.hom) ≫ jR.map t := fun t => by
    rw [jR.map_comp, jR.map_comp]
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact congrArg (fun t => _ ≫ t) ((key _).trans ((congrArg (fun t => _ ≫ _ ≫ t) h).trans (key _).symm))

/-- Algebra of `sqQ_pasteE`. -/
theorem paste_alg {C : Type*} [Category C] {S S' A0 A1 A2 A3 A4 A5 : C} (p1 : S ≅ A0) (p2 : S ≅ A1) (m : A1 ⟶ A2)
    (p3 : S' ≅ A2) (p4 : S' ≅ A3) (t : S ⟶ S') (a1 : p2.hom ≫ m = t ≫ p3.hom) (r : A0 ⟶ A4) (p5 : S ≅ A5)
    (n : A5 ≅ A4) (a2 : p5.hom ≫ n.hom = p1.hom ≫ r) (n' : A5 ⟶ A3) (a3 : p5.hom ≫ n' = t ≫ p4.hom)
    (s1 : A0 ⟶ A1) (h1 : s1 = p1.inv ≫ p2.hom) (s2 : A2 ⟶ A3) (h2 : s2 = p3.inv ≫ p4.hom) (s3 : A4 ⟶ A3)
    (h3 : s3 = n.inv ≫ n') : s1 ≫ m ≫ s2 = r ≫ s3 := by
  subst h1 h2 h3
  rw [← cancel_epi p1.hom, ← reassoc_of% a2, Iso.hom_inv_id_assoc, a3, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% a1, Iso.hom_inv_id_assoc]

section FunctorLevel

variable {A B C A' B' C' : Type*} [Category A] [Category B] [Category C] [Category A'] [Category B'] [Category C']
  {iR : B ⥤ A} {iL : A ⥤ B} {iR' : B' ⥤ A'} {iL' : A' ⥤ B'} {L : C ⥤ B} {R : B ⥤ C} {L' : C' ⥤ B'} {R' : B' ⥤ C'}
  {PP : A ⥤ A'} {PZ : B ⥤ B'} {PX : C ⥤ C'} {E : A ⥤ C} {E' : A' ⥤ C'}

/-- `unit_kapE` at the functor level. -/
theorem unitKap_gen (η : 𝟭 C ⟶ L ⋙ R) (η' : 𝟭 C' ⟶ L' ⋙ R') (sqj : R ⋙ PX ≅ PZ ⋙ R')
    (cell : PX ⋙ L' ⟶ L ⋙ PZ) (G : C) (P : PZ.obj (L.obj G) ≅ L'.obj (PX.obj G)) (hP : P.inv = cell.app G)
    (h1 : PX.map (η.app G) ≫ sqj.hom.app (L.obj G) = η'.app (PX.obj G) ≫ R'.map (cell.app G))
    (κ : PX.obj (R.obj (L.obj G)) ⟶ R'.obj (L'.obj (PX.obj G))) (hκ : κ = sqj.hom.app (L.obj G) ≫ R'.map P.hom) :
    PX.map (η.app G) ≫ κ = η'.app (PX.obj G) := by
  subst hκ
  rw [reassoc_of% h1, ← hP, ← R'.map_comp, P.inv_hom_id, R'.map_id]
  exact Category.comp_id _

/-- `extS_tau` at the functor level. -/
theorem extTau_gen (ε : iR ⋙ iL ⟶ 𝟭 B) (ε' : iR' ⋙ iL' ⟶ 𝟭 B') (pe : E ≅ iL ⋙ R) (pe' : E' ≅ iL' ⋙ R')
    (bc : iR ⋙ PP ⟶ PZ ⋙ iR') (sqi : PP ⋙ iL' ≅ iL ⋙ PZ) (sqj : R ⋙ PX ≅ PZ ⋙ R') (sqe : PP ⋙ E' ≅ E ⋙ PX)
    (G : C) (P : PZ.obj (L.obj G) ≅ L'.obj (PX.obj G)) (x : PP.obj (iR.obj (L.obj G)) ⟶ iR'.obj (L'.obj (PX.obj G)))
    (hx : x = bc.app (L.obj G) ≫ iR'.map P.hom)
    (H1 : iL'.map (bc.app (L.obj G)) ≫ ε'.app (PZ.obj (L.obj G)) =
      sqi.hom.app (iR.obj (L.obj G)) ≫ PZ.map (ε.app (L.obj G)))
    (H4 : sqe.hom.app (iR.obj (L.obj G)) ≫ PX.map (pe.hom.app (iR.obj (L.obj G))) ≫
        sqj.hom.app (iL.obj (iR.obj (L.obj G))) =
      pe'.hom.app (PP.obj (iR.obj (L.obj G))) ≫ R'.map (sqi.hom.app (iR.obj (L.obj G))))
    (κ : PX.obj (R.obj (L.obj G)) ⟶ R'.obj (L'.obj (PX.obj G))) (hκ : κ = sqj.hom.app (L.obj G) ≫ R'.map P.hom)
    (τ : E.obj (iR.obj (L.obj G)) ⟶ R.obj (L.obj G))
    (hτ : τ = pe.hom.app (iR.obj (L.obj G)) ≫ R.map (ε.app (L.obj G)))
    (τ' : E'.obj (iR'.obj (L'.obj (PX.obj G))) ⟶ R'.obj (L'.obj (PX.obj G)))
    (hτ' : τ' = pe'.hom.app (iR'.obj (L'.obj (PX.obj G))) ≫ R'.map (ε'.app (L'.obj (PX.obj G)))) :
    E'.map x ≫ τ' = sqe.hom.app (iR.obj (L.obj G)) ≫ PX.map τ ≫ κ := by
  subst hκ hτ hτ'
  have n1 := pe'.hom.naturality x
  have n2 : iL'.map (iR'.map P.hom) ≫ ε'.app (L'.obj (PX.obj G)) = ε'.app (PZ.obj (L.obj G)) ≫ P.hom :=
    ε'.naturality P.hom
  have n3 : PX.map (R.map (ε.app (L.obj G))) ≫ sqj.hom.app (L.obj G) =
      sqj.hom.app (iL.obj (iR.obj (L.obj G))) ≫ R'.map (PZ.map (ε.app (L.obj G))) :=
    sqj.hom.naturality (ε.app (L.obj G))
  simp only [Functor.comp_map] at n1
  have n4 : iL'.map x ≫ ε'.app (L'.obj (PX.obj G)) =
      sqi.hom.app (iR.obj (L.obj G)) ≫ PZ.map (ε.app (L.obj G)) ≫ P.hom := by
    rw [hx, iL'.map_comp, Category.assoc, n2, reassoc_of% H1]
  rw [reassoc_of% n1, ← R'.map_comp, n4, R'.map_comp, R'.map_comp, PX.map_comp, Category.assoc,
    reassoc_of% n3, ← reassoc_of% H4]

end FunctorLevel

variable {Λ : Type} [CommRing Λ]

section Tau

variable {X Z P : Scheme.{0}} (j : X ⟶ Z) [Etale j] (i : Z ⟶ P) (e : X ⟶ P) (he : e = j ≫ i)

/-- **The restriction of `i_* j_! G` to `X`** (target: `j^* j_! G`). All proofs (and `Etale j`) are variables, so that
the body contains no abstracted `_proof_k` (KERNEL RULE s16). -/
def tauE (G : EtSh Λ X) :
    (pull e Λ).obj ((push i Λ).obj ((lsh j Λ).obj G)) ⟶ (pull j Λ).obj ((lsh j Λ).obj G) :=
  (cmp ((pullCompIso' Λ j i e he).hom.app ((push i Λ).obj ((lsh j Λ).obj G)))
    ((pull j Λ).map ((pullAdj i Λ).counit.app ((lsh j Λ).obj G))) :)

theorem tauE_def (G : EtSh Λ X) : tauE j i e he G =
    (pullCompIso' Λ j i e he).hom.app ((push i Λ).obj ((lsh j Λ).obj G)) ≫
      (pull j Λ).map ((pullAdj i Λ).counit.app ((lsh j Λ).obj G)) :=
  cmp_eq ((pullCompIso' Λ j i e he).hom.app ((push i Λ).obj ((lsh j Λ).obj G)))
    ((pull j Λ).map ((pullAdj i Λ).counit.app ((lsh j Λ).obj G)))

theorem tauE_map {A : EtSh Λ P} {G : EtSh Λ X} (u : A ⟶ (push i Λ).obj ((lsh j Λ).obj G)) :
    (pull e Λ).map u ≫ tauE j i e he G = (pullCompIso' Λ j i e he).hom.app A ≫
      (pull j Λ).map ((pull i Λ).map u ≫ (pullAdj i Λ).counit.app ((lsh j Λ).obj G)) := by
  have h := (pullCompIso' Λ j i e he).hom.naturality u
  simp only [Functor.comp_map] at h
  rw [tauE_def, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h).trans (Category.assoc _ _ _))

theorem tauE_nat {G G' : EtSh Λ X} (a : G ⟶ G') :
    (pull e Λ).map ((push i Λ).map ((lsh j Λ).map a)) ≫ tauE j i e he G' =
      tauE j i e he G ≫ (pull j Λ).map ((lsh j Λ).map a) := by
  have h2 := (pullAdj i Λ).counit.naturality ((lsh j Λ).map a)
  simp only [Functor.comp_map, Functor.id_map] at h2
  refine (tauE_map j i e he ((push i Λ).map ((lsh j Λ).map a))).trans ?_
  rw [h2, Functor.map_comp, tauE_def, Category.assoc]

end Tau

/-- **Maps into `c.ext G'` are determined by their restriction to `X`.** -/
theorem tauE_inj {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (e : X ⟶ c.P) (he : e = c.j ≫ c.i)
    {A : EtSh Λ c.P} {G G' : EtSh Λ X} (φ : (push c.i Λ).obj ((lsh c.j Λ).obj G) ≅ A)
    (u v : A ⟶ (push c.i Λ).obj ((lsh c.j Λ).obj G'))
    (h : (pull e Λ).map u ≫ tauE c.j c.i e he G' = (pull e Λ).map v ≫ tauE c.j c.i e he G') : u = v := by
  have h' := ((tauE_map c.j c.i e he u).symm.trans h).trans (tauE_map c.j c.i e he v)
  exact res_inj_gen (pullAdj c.i Λ) (lshPullAdj c.j Λ) (G := G) φ u v ((cancel_epi _).1 h')

section Sq

variable {X' B' X B : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB)

section Kap

variable {X X' Z Z' : Scheme.{0}} (j : X ⟶ Z) [Etale j] (j' : X' ⟶ Z') [Etale j'] (gX : X' ⟶ X) (gZ : Z' ⟶ Z)
  (w : gX ≫ j = j' ≫ gZ)

/-- The comparison `gX^* j^* j_! G ⟶ j'^* j'_! gX^* G` (for `P` the base change `gZ^* j_! G ≅ j'_! gX^* G`). -/
def kapE (G : EtSh Λ X) (P : (pull gZ Λ).obj ((lsh j Λ).obj G) ≅ (lsh j' Λ).obj ((pull gX Λ).obj G)) :
    (pull gX Λ).obj ((pull j Λ).obj ((lsh j Λ).obj G)) ⟶
      (pull j' Λ).obj ((lsh j' Λ).obj ((pull gX Λ).obj G)) :=
  (cmp ((Mate.sqQ (Λ := Λ) j' j gZ gX w).hom.app ((lsh j Λ).obj G)) ((pull j' Λ).map P.hom) :)

theorem kapE_def (G : EtSh Λ X) (P : (pull gZ Λ).obj ((lsh j Λ).obj G) ≅ (lsh j' Λ).obj ((pull gX Λ).obj G)) :
    kapE j j' gX gZ w G P =
      (Mate.sqQ (Λ := Λ) j' j gZ gX w).hom.app ((lsh j Λ).obj G) ≫ (pull j' Λ).map P.hom :=
  cmp_eq ((Mate.sqQ (Λ := Λ) j' j gZ gX w).hom.app ((lsh j Λ).obj G)) ((pull j' Λ).map P.hom)

end Kap

/-- `kapE` against the units. -/
theorem unit_kapE (G : EtSh Λ X) :
    (pull q.gX Λ).map ((lshPullAdj c.j Λ).unit.app G) ≫
        kapE c.j c'.j q.gX q.gZ q.pbj.w G (pullLshSq q.pbj G) =
      (lshPullAdj c'.j Λ).unit.app ((pull q.gX Λ).obj G) :=
  unitKap_gen (lshPullAdj c.j Λ).unit (lshPullAdj c'.j Λ).unit
    (Mate.sqQ (Λ := Λ) c'.j c.j q.gZ q.gX q.pbj.w) (lshCell Λ c.j q.gZ q.gX c'.j q.pbj.w) G (pullLshSq q.pbj G)
    (pullLshSq_inv_eq q.pbj G) (RamanujanPetersson.EtArithP.unit_lshCell (Λ := Λ) c.j q.gZ q.gX c'.j q.pbj.w G) _
    (kapE_def c.j c'.j q.gX q.gZ q.pbj.w G (pullLshSq q.pbj G))

end Sq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtArith_C1_PsiA =====
section

/-!
# S4-EtArith-C1, R3c-1 (PsiA): the transport cells restricted to the open (generic)

* `bcCell_id`: the base change cell of the square `𝟙 ≫ ι = ι ≫ 𝟙` is `ι^*(pushId) ≫ pushId⁻¹`
  (`pullIdIso` = `leftAdjointUniq`, unitors `pullIdIso_left/right`);
* `trJ_unit`: `eX^*(η_N) ≫ sqQ ≫ j^*(trJ_N) = η_{eX^* N}` for `η` the unit of `j_! ⊣ j^*` (mate of `lshCell`);
* `resPullSig_inv_app`: `resPullSig⁻¹ = σ^*(pullIsoRes⁻¹) ≫ sqQ ≫ pullIsoRes`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA RamanujanPetersson.EtLeray

universe u

section Id

variable {Λ : Type u} [CommRing Λ] {X Xs : Scheme.{u}} (ι : Xs ⟶ X) (w : 𝟙 Xs ≫ ι = ι ≫ 𝟙 X)

theorem pullAdj_id_unit (Y : EtSh Λ Xs) : (pullAdj (𝟙 Xs) Λ).unit.app Y =
    (pushId Λ Xs).inv.app Y ≫ (push (𝟙 Xs) Λ).map ((pullIdIso Λ Xs).inv.app Y) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (pullAdj (𝟙 Xs) Λ)
    (Adjunction.id.ofNatIsoRight (pushId Λ Xs).symm) Y
  rw [pushIdAdj_unit_app] at h
  rw [← h, Category.assoc, ← Functor.map_comp]
  change _ = _ ≫ (push (𝟙 Xs) Λ).map (((pullIdIso Λ Xs).hom ≫ (pullIdIso Λ Xs).inv).app Y)
  rw [Iso.hom_inv_id, NatTrans.id_app]
  simp

theorem pullAdj_id_counit (Y : EtSh Λ X) : (pullAdj (𝟙 X) Λ).counit.app Y =
    (pullIdIso Λ X).hom.app ((push (𝟙 X) Λ).obj Y) ≫ (pushId Λ X).hom.app Y := by
  rw [← Adjunction.leftAdjointUniq_hom_app_counit (pullAdj (𝟙 X) Λ)
    (Adjunction.id.ofNatIsoRight (pushId Λ X).symm) Y]
  simp
  rfl

/-- `pullCongr` hom-then-inverse is `pullCongr` inverse. -/
theorem pullCongr_hom_inv {Z W : Scheme.{u}} {f f' f'' : Z ⟶ W} (h1 : f = f') (h2 : f'' = f') (h3 : f'' = f)
    (F : EtSh Λ W) : (pullCongr Λ h1).hom.app F ≫ (pullCongr Λ h2).inv.app F = (pullCongr Λ h3).inv.app F := by
  subst h1 h3
  simp [pullCongr]

theorem sqQ_id (M : EtSh Λ X) : (Mate.sqQ ι ι (𝟙 X) (𝟙 Xs) w).hom.app M ≫
    (pull ι Λ).map ((pullIdIso Λ X).hom.app M) = (pullIdIso Λ Xs).hom.app ((pull ι Λ).obj M) := by
  have hl' : (pullIdIso Λ Xs).hom.app ((pull ι Λ).obj M) =
      (pullCompIso' Λ (𝟙 Xs) ι ι (Category.id_comp ι).symm).inv.app M :=
    (Iso.hom_comp_eq_id ((pullCompIso' Λ (𝟙 Xs) ι ι (Category.id_comp ι).symm).app M)).1
      (pullIdIso_left (Λ := Λ) ι M)
  have hr' : (pull ι Λ).map ((pullIdIso Λ X).hom.app M) =
      (pullCompIso' Λ ι (𝟙 X) ι (Category.comp_id ι).symm).inv.app M :=
    (Iso.hom_comp_eq_id ((pullCompIso' Λ ι (𝟙 X) ι (Category.comp_id ι).symm).app M)).1
      (pullIdIso_right (Λ := Λ) ι M)
  rw [hr']
  refine Eq.trans ?_ hl'.symm
  rw [Mate.sqQ_hom_app]
  simp only [pullCompIso', Iso.trans_inv, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [pullCongr_hom_inv (Λ := Λ) w (Category.comp_id ι).symm (Category.id_comp ι).symm M]

/-- **The base change cell of `𝟙 ≫ ι = ι ≫ 𝟙`** is `ι^*(pushId) ≫ pushId⁻¹`. -/
theorem bcCell_id (G : EtSh Λ X) : (bcCell Λ ι ι (𝟙 X) (𝟙 Xs) w).app G =
    (pull ι Λ).map ((pushId Λ X).hom.app G) ≫ (pushId Λ Xs).inv.app ((pull ι Λ).obj G) := by
  have hs := sqQ_id (Λ := Λ) ι w ((push (𝟙 X) Λ).obj G)
  rw [bcCell_app, pullAdj_id_unit, pullAdj_id_counit, CategoryTheory.Functor.map_comp (pull ι Λ),
    reassoc_of% hs, Category.assoc, ← CategoryTheory.Functor.map_comp (push (𝟙 Xs) Λ), Iso.inv_hom_id_app_assoc]
  exact ((pushId Λ Xs).inv.naturality _).symm

end Id

section GenUnit

end GenUnit

section TrJ

end TrJ

section Res

end Res

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtCupA_MD =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): base change of an isomorphism characterised on the open part

* `idE u hu : u^* ≅ 𝟭` for `u = 𝟙`, `idE_coh`;
* **`key_bc_gen`**: if `key : R^n π_! F ≅ d.ext (R^n f_! F)` is characterised by its restriction along `d.j ≫ d.i`
  (a `bcS`), and the same for `key'`, then `key` is compatible with base change.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

/-- The algebra of `key_bc_gen`. -/
theorem key_alg {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B'] (PP : A ⥤ A')
    (E : A ⥤ B) (E' : A' ⥤ B') (PY : B ⥤ B') (σ : PP ⋙ E' ⟶ E ⋙ PY) {K D : A} (key : K ⟶ D) {G1 G T : B}
    (τ : E.obj D ⟶ T) (b : E.obj K ⟶ G1) (r : G1 ⟶ G) (η : G ⟶ T) (hk : E.map key ≫ τ = b ≫ r ≫ η)
    {D1 D' K' : A'} {T1 T' G' G1' : B'} (x : PP.obj D ⟶ D1) (τ1 : E'.obj D1 ⟶ T1) (κ : PY.obj T ⟶ T1)
    (hx : E'.map x ≫ τ1 = σ.app D ≫ PY.map τ ≫ κ) (y : D1 ⟶ D') (τ' : E'.obj D' ⟶ T') (v : T1 ⟶ T')
    (hy : E'.map y ≫ τ' = τ1 ≫ v) (η1 : PY.obj G ⟶ T1) (hη : PY.map η ≫ κ = η1) (TY : PY.obj G ⟶ G')
    (η' : G' ⟶ T') (hv : η1 ≫ v = TY ≫ η') (TP : PP.obj K ⟶ K') (key' : K' ⟶ D') (b' : E'.obj K' ⟶ G1')
    (r' : G1' ⟶ G') (hk' : E'.map key' ≫ τ' = b' ≫ r' ≫ η')
    (hsq : σ.app K ≫ PY.map b ≫ PY.map r ≫ TY = E'.map TP ≫ b' ≫ r') :
    E'.map (PP.map key ≫ x ≫ y) ≫ τ' = E'.map (TP ≫ key') ≫ τ' := by
  have hn := σ.naturality key
  simp only [Functor.comp_map] at hn
  rw [E'.map_comp, E'.map_comp, E'.map_comp, Category.assoc, Category.assoc, Category.assoc, hy, reassoc_of% hx,
    reassoc_of% hn, ← PY.map_comp_assoc, hk, hk', PY.map_comp, PY.map_comp, Category.assoc, Category.assoc,
    reassoc_of% hη, hv, reassoc_of% hsq]

/-- `key_sq` at the functor level. -/
theorem keySq_gen {X X' Y Y' P P' : Type*} [Category X] [Category X'] [Category Y] [Category Y'] [Category P]
    [Category P'] {RP : X ⥤ P} {RY : X ⥤ Y} {RP' : X' ⥤ P'} {RY' : X' ⥤ Y'} {kX kY : X ⥤ X'} {U : X ⥤ X}
    {U' : X' ⥤ X'} {PP : P ⥤ P'} {PY : Y ⥤ Y'} {E : P ⥤ Y} {E' : P' ⥤ Y'} (bP : RP ⋙ PP ⟶ kX ⋙ RP')
    (bW : RP ⋙ E ⟶ U ⋙ RY) (bY : RY ⋙ PY ⟶ kY ⋙ RY') (bW' : RP' ⋙ E' ⟶ U' ⋙ RY') (σ : PP ⋙ E' ≅ E ⋙ PY)
    (sX : kX ⋙ U' ≅ U ⋙ kY) (i : U ≅ 𝟭 X) (i' : U' ≅ 𝟭 X') (cc : kY ≅ kX) (F : X)
    (H : E'.map (bP.app F) ≫ bW'.app (kX.obj F) ≫ RY'.map (sX.hom.app F) =
      (σ.hom.app (RP.obj F) ≫ PY.map (bW.app F)) ≫ bY.app (U.obj F))
    (hc : sX.hom.app F ≫ kY.map (i.hom.app F) ≫ cc.hom.app F = i'.hom.app (kX.obj F)) :
    σ.hom.app (RP.obj F) ≫ PY.map (bW.app F) ≫ PY.map (RY.map (i.hom.app F)) ≫ bY.app F ≫ RY'.map (cc.hom.app F) =
      E'.map (bP.app F) ≫ bW'.app (kX.obj F) ≫ RY'.map (i'.hom.app (kX.obj F)) := by
  have hn : PY.map (RY.map (i.hom.app F)) ≫ bY.app F = bY.app (U.obj F) ≫ RY'.map (kY.map (i.hom.app F)) :=
    bY.naturality (i.hom.app F)
  rw [← hc, RY'.map_comp, RY'.map_comp, reassoc_of% H, reassoc_of% hn]

theorem idComp_gen {A : Type*} [Category A] {P : A ⥤ A} (i : P ≅ 𝟭 A) (c : P ≅ P ⋙ P) (F : A)
    (h : c.hom.app F ≫ i.hom.app (P.obj F) = 𝟙 _) :
    c.hom.app F ≫ P.map (i.hom.app F) ≫ i.hom.app F = i.hom.app F := by
  have h2 : P.map (i.hom.app F) ≫ i.hom.app F = i.hom.app (P.obj F) ≫ i.hom.app F := i.hom.naturality (i.hom.app F)
  rw [h2, reassoc_of% h]

theorem idCoh_gen {A B : Type*} [Category A] [Category B] {K : A ⥤ B} {U : A ⥤ A} {U' : B ⥤ B} (i : U ≅ 𝟭 A)
    (i' : U' ≅ 𝟭 B) (s : K ⋙ U' ≅ U ⋙ K) (F : A) (h : s.hom.app F ≫ K.map (i.hom.app F) = i'.hom.app (K.obj F))
    (r : K ≅ K) (hr : r = Iso.refl K) :
    s.hom.app F ≫ K.map (i.hom.app F) ≫ r.hom.app F = i'.hom.app (K.obj F) := by
  subst hr
  rw [← h]
  exact congrArg (fun t => _ ≫ t) (Category.comp_id _)

variable {Λ : Type} [CommRing Λ]

variable (Λ) in
/-- `u^* ≅ 𝟭` for `u = 𝟙`. -/
def idE {X : Scheme.{0}} (u : X ⟶ X) (hu : u = 𝟙 X) : pull u Λ ≅ 𝟭 (EtSh Λ X) :=
  pullCongr Λ hu ≪≫ pullIdIso Λ X

theorem pullCongr_rfl {X Y : Scheme.{0}} (k : X ⟶ Y) (h : k = k) : pullCongr Λ h = Iso.refl (pull k Λ) := rfl

theorem idE_rfl {X : Scheme.{0}} : idE Λ (𝟙 X) rfl = pullIdIso Λ X := by
  rw [idE, pullCongr_rfl]
  exact Iso.refl_trans _

/-- `idE` of a composite of identities (isomorphisms as variables: `subst` changes proofs, which the kernel only
compares cheaply directly below the regular heads `idE`, `pullCompIso'`). -/
theorem idE_comp_aux {X : Scheme.{0}} (u : X ⟶ X) (h : u = 𝟙 X ≫ 𝟙 X) (hu : u = 𝟙 X) (F : EtSh Λ X)
    (c : pull u Λ ≅ pull (𝟙 X) Λ ⋙ pull (𝟙 X) Λ) (hc : c = pullCompIso' Λ (𝟙 X) (𝟙 X) u h)
    (i : pull u Λ ≅ 𝟭 (EtSh Λ X)) (hi : i = idE Λ u hu) :
    c.hom.app F ≫ (pull (𝟙 X) Λ).map ((pullIdIso Λ X).hom.app F) ≫ (pullIdIso Λ X).hom.app F = i.hom.app F := by
  subst hu
  have hi' : i = pullIdIso Λ X := hi.trans idE_rfl
  have hc' : c = pullCompIso' Λ (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp (𝟙 X)).symm := hc
  clear hi hc
  subst hi' hc'
  exact idComp_gen (pullIdIso Λ X) (pullCompIso' Λ (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp (𝟙 X)).symm) F
    (pullIdIso_left (Λ := Λ) (𝟙 X) F)

/-- Coherence of `idE` with a pull square (isomorphisms as variables). -/
theorem idE_coh_aux {X X' : Scheme.{0}} (k k' : X' ⟶ X) (hk : k = k') (u : X ⟶ X) (hu : u = 𝟙 X) (u' : X' ⟶ X')
    (hu' : u' = 𝟙 X') (w : u' ≫ k' = k ≫ u) (F : EtSh Λ X) (s : pull k' Λ ⋙ pull u' Λ ≅ pull u Λ ⋙ pull k Λ)
    (hs : s = Mate.sqQ (Λ := Λ) k k' u u' w) (i : pull u Λ ≅ 𝟭 (EtSh Λ X)) (hi : i = idE Λ u hu)
    (i' : pull u' Λ ≅ 𝟭 (EtSh Λ X')) (hi' : i' = idE Λ u' hu') (r : pull k Λ ≅ pull k' Λ)
    (hr : r = pullCongr Λ hk) :
    s.hom.app F ≫ (pull k Λ).map (i.hom.app F) ≫ r.hom.app F = i'.hom.app ((pull k' Λ).obj F) := by
  subst hk hu hu'
  have h1 : i = pullIdIso Λ X := hi.trans idE_rfl
  have h2 : i' = pullIdIso Λ X' := hi'.trans idE_rfl
  have h3 : r = Iso.refl (pull k Λ) := hr
  have h4 : s = Mate.sqQ (Λ := Λ) k k (𝟙 X) (𝟙 X') w := hs
  clear hi hi' hr hs
  subst h1 h2 h4
  exact idCoh_gen (pullIdIso Λ X) (pullIdIso Λ X') (Mate.sqQ (Λ := Λ) k k (𝟙 X) (𝟙 X') w) F
    (RamanujanPetersson.EtArithC1.sqQ_id (Λ := Λ) k w F) r h3

theorem idE_coh {X X' : Scheme.{0}} (k k' : X' ⟶ X) (hk : k = k') (u : X ⟶ X) (hu : u = 𝟙 X) (u' : X' ⟶ X')
    (hu' : u' = 𝟙 X') (w : u' ≫ k' = k ≫ u) (F : EtSh Λ X) :
    (Mate.sqQ (Λ := Λ) k k' u u' w).hom.app F ≫ (pull k Λ).map ((idE Λ u hu).hom.app F) ≫
        (pullCongr Λ hk).hom.app F = (idE Λ u' hu').hom.app ((pull k' Λ).obj F) :=
  idE_coh_aux k k' hk u hu u' hu' w F _ rfl _ rfl _ rfl _ rfl

section Key

end Key

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MEa =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): `bcS` in unbundled variables

`extU gX hgX gZ gP ...` (for `gX = 𝟙`) is `extS` followed by `gX^* F ≅ F`, and `cmR R a e = a ≫ R.map e`, both as
REGULAR definitions whose arguments are only functors, schemes, morphisms and proofs. Two instances with
definitionally equal scheme data are then compared argument by argument by the kernel (KERNEL RULE s16).

* `bcU_bcS`: `bcS.app F ≫ R^n_!(gX^* F ≅ F)` is `cmR (bcMorSq ..) (extU ..)` at the fields of the `CptSq`;
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

/-- `a ≫ R.map e` as a regular definition. -/
def cmR {C D : Type*} [Category C] [Category D] (R : C ⥤ D) {A0 : D} {C0 C1 : C} (a : A0 ⟶ R.obj C0) (e : C0 ⟶ C1) :
    A0 ⟶ R.obj C1 := a ≫ R.map e

theorem cmR_of {C D : Type*} [Category C] [Category D] (R : C ⥤ D) {A0 : D} {C0 C1 : C} (a : A0 ⟶ R.obj C0)
    {e e' : C0 ⟶ C1} (he : e = e') : a ≫ R.map e = cmR R a e' := by
  subst he
  rfl

/-- Algebra of `bcU_bcS`: every object has its own name for each spelling, so that the kernel compares objects only
in the object equations. -/
theorem cmR_heq {B C D : Type*} [Category B] [Category C] [Category D] (R : C ⥤ D) (I : B ⥤ C)
    {A0 A1 A2 X0 Y0 Z0 A : D} {C0 E0 E1 : C} {B0 B1 B2 : B} (b : A0 ⟶ A1) (m : A1 ⟶ A2) (a0 : X0 ⟶ Y0) (r0 : Y0 ⟶ Z0)
    (a : A ⟶ R.obj C0) (e0 : E0 ⟶ E1) (p : C0 ⟶ I.obj B0) (l : B0 ⟶ B1) (t : B1 ⟶ B2) (x : C0 ⟶ I.obj B2)
    (hX : X0 = A0) (hZ : Z0 = A1) (hA : A = A0) (hY : Y0 = R.obj C0) (hE0 : E0 = C0) (hE1 : E1 = I.obj B1)
    (h1 : A1 = R.obj (I.obj B1)) (h2 : A2 = R.obj (I.obj B2)) (hb : HEq b (a0 ≫ r0)) (ha : HEq a0 a)
    (hr : HEq r0 (R.map e0)) (he : HEq e0 (p ≫ I.map l)) (hm : HEq m (R.map (I.map t)))
    (hx : x = p ≫ I.map (l ≫ t)) : HEq (b ≫ m) (cmR R a x) := by
  subst hX hA hE0 hE1 hZ hY h2 hx
  subst h1
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hm
  refine heq_of_eq ?_
  simp only [cmR, Functor.map_comp, Category.assoc]

variable {Λ : Type} [CommRing Λ]

section Def

variable {X Z' Z P' P : Scheme.{0}} (gX : X ⟶ X) (hgX : gX = 𝟙 X) (gZ : Z' ⟶ Z) (gP : P' ⟶ P)
  (j : X ⟶ Z) [Etale j] (i : Z ⟶ P) [IsClosedImmersion i]
  (j' : X ⟶ Z') [Etale j'] (i' : Z' ⟶ P') [IsClosedImmersion i']
  (sqj : IsPullback gX j' j gZ) (sqi : IsPullback gZ i' i gP)

/-- `extS` of a `CptSq` with `gX = 𝟙`, followed by `gX^* F ≅ F`, in unbundled variables. -/
def extU (F : EtSh Λ X) :
    (pull gP Λ).obj ((push i Λ).obj ((lsh j Λ).obj F)) ⟶ (push i' Λ).obj ((lsh j' Λ).obj F) :=
  (cmp (pullPushSq sqi ((lsh j Λ).obj F)).hom
      ((push i' Λ).map (cmp (pullLshSq sqj F).hom ((lsh j' Λ).map (Y := F) ((idE Λ gX hgX).hom.app F)))) :)

theorem extU_def (F : EtSh Λ X) : extU gX hgX gZ gP j i j' i' sqj sqi F =
    (pullPushSq sqi ((lsh j Λ).obj F)).hom ≫
      (push i' Λ).map ((pullLshSq sqj F).hom ≫ (lsh j' Λ).map (Y := F) ((idE Λ gX hgX).hom.app F)) := rfl

end Def

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MA =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): generic lemmas for the characterisation of `keyIso`

* `bcMorGen_one`: the base change morphism of an identity cell is the identity;
* **`core_counit_gen`**: `Ld'(bcMorGen β) ≫ bcMorGen β' ≫ R^q(εc) = εd` (a derived push followed by the derived pull);
* **`key_chi`**: the shape of `keyIso`, restricted along `j^* i^*`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

section One

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  [HasInjectiveResolutions C] [HasInjectiveResolutions C']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive]

/-- The identity cell. -/
def oneCell : R ⋙ 𝟭 D ⟶ 𝟭 C ⋙ R := (Functor.rightUnitor R).hom ≫ (Functor.leftUnitor R).inv

theorem oneCell_app (X : C) : (oneCell R).app X = 𝟙 (R.obj X) := Category.comp_id _

instance : IsIso (oneCell R) := by unfold oneCell; infer_instance

/-- **The base change morphism of the identity cell is the identity.** -/
theorem bcMorGen_one (q : ℕ) (X : C) : bcMorGen R R (𝟭 C) (𝟭 D) (oneCell R) q X = 𝟙 _ := by
  have hi : IsIso (bcMorGen R R (𝟭 C) (𝟭 D) (oneCell R) q X) := isIso_bcMorGen _ _ _ _ _ _ _
  have hs : SqHom R R (oneCell R) (pasteβ R R R (𝟭 C) (𝟭 D) (oneCell R) (𝟭 C) (𝟭 D) (oneCell R))
      (Lc := 𝟭 C) (Lc₂ := 𝟭 C ⋙ 𝟭 C) (Ld := 𝟭 D) (Ld₂ := 𝟭 D ⋙ 𝟭 D)
      (Functor.leftUnitor (𝟭 C)).inv (Functor.leftUnitor (𝟭 D)).inv := fun X => by
    rw [pasteβ_app, oneCell_app]
    simp
    exact oneCell_app R X
  have h := bcMorGen_paste_tr R R R (𝟭 C) (𝟭 D) (oneCell R) (𝟭 C) (𝟭 D) (oneCell R) (oneCell R)
    (Functor.leftUnitor (𝟭 C)).inv (Functor.leftUnitor (𝟭 D)).inv hs q X
  simp only [Functor.leftUnitor_inv_app, CategoryTheory.Functor.map_id, Functor.id_map] at h
  have h' : bcMorGen R R (𝟭 C) (𝟭 D) (oneCell R) q X ≫ bcMorGen R R (𝟭 C) (𝟭 D) (oneCell R) q X =
      bcMorGen R R (𝟭 C) (𝟭 D) (oneCell R) q X :=
    (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))
  rw [← cancel_epi (bcMorGen R R (𝟭 C) (𝟭 D) (oneCell R) q X)]
  exact h'.trans (Category.comp_id _).symm

variable (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology] (β : R ⋙ Ld ⟶ Lc ⋙ R')
  (Lc' : C' ⥤ C) [Lc'.Additive] [Lc'.PreservesHomology] [Lc'.PreservesMonomorphisms]
  (Ld' : D' ⥤ D) [Ld'.Additive] [Ld'.PreservesHomology] (β' : R' ⋙ Ld' ⟶ Lc' ⋙ R)
  [(Lc ⋙ Lc').PreservesHomology] [(Lc ⋙ Lc').PreservesMonomorphisms] [(Ld ⋙ Ld').PreservesHomology]
  (εc : Lc ⋙ Lc' ⟶ 𝟭 C) (εd : Ld ⋙ Ld' ⟶ 𝟭 D)

/-- **A derived push followed by the derived pull**: the counits correspond. -/
theorem core_counit_gen
    (hs : ∀ X, Ld'.map (β.app X) ≫ β'.app (Lc.obj X) ≫ R.map (εc.app X) = εd.app (R.obj X)) (q : ℕ) (X : C) :
    Ld'.map (bcMorGen R R' Lc Ld β q X) ≫ bcMorGen R' R Lc' Ld' β' q (Lc.obj X) ≫
        (R.rightDerived q).map (εc.app X) = εd.app ((R.rightDerived q).obj X) := by
  have hs' : SqHom R R (pasteβ R R' R Lc Ld β Lc' Ld' β') (oneCell R) εc εd := fun X => by
    rw [pasteβ_app, oneCell_app, Category.assoc, hs]
    exact Category.comp_id _
  have h := bcMorGen_transport R R (pasteβ R R' R Lc Ld β Lc' Ld' β') (oneCell R) εc εd hs' q X
  rw [bcMorGen_paste, bcMorGen_one, Category.assoc] at h
  exact h.symm.trans (Category.comp_id _)

/-- `core_counit_gen` with the push morphism given as the inverse of an isomorphism `T`. -/
theorem core_counit_hom
    (hs : ∀ X, Ld'.map (β.app X) ≫ β'.app (Lc.obj X) ≫ R.map (εc.app X) = εd.app (R.obj X)) (q : ℕ) (X : C)
    (T : (R'.rightDerived q).obj (Lc.obj X) ≅ Ld.obj ((R.rightDerived q).obj X))
    (hT : T.inv = bcMorGen R R' Lc Ld β q X) :
    Ld'.map T.hom ≫ εd.app ((R.rightDerived q).obj X) =
      bcMorGen R' R Lc' Ld' β' q (Lc.obj X) ≫ (R.rightDerived q).map (εc.app X) := by
  rw [← core_counit_gen R R' Lc Ld β Lc' Ld' β' εc εd hs q X, ← hT, ← Ld'.map_comp_assoc, T.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end One

section Chi

variable {A : Type*} [Category A] {B : Type*} [Category B] {C : Type*} [Category C] (iL : A ⥤ B) (iR : B ⥤ A)
  (εi : iR ⋙ iL ⟶ 𝟭 B) {L : C ⥤ B} {R R' : B ⥤ C} (adj : L ⊣ R') (adjP : L ⊣ R) (e : R ≅ R')
  (hP : ∀ N : B, adjP.counit.app N = L.map (e.hom.app N) ≫ adj.counit.app N)

include hP in
/-- **The shape of `keyIso` restricted along `j^* i^*`.** -/
theorem key_chi {K : A} {M : B} {G : C} (cl : K ≅ iR.obj M) (o : R.obj M ≅ G) [IsIso (adj.counit.app M)] :
    R.map (iL.map (cl ≪≫ iR.mapIso ((asIso (adj.counit.app M)).symm ≪≫ L.mapIso ((e.app M).symm ≪≫ o))).hom) ≫
        R.map (εi.app (L.obj G)) =
      R.map (iL.map cl.hom ≫ εi.app M) ≫ o.hom ≫ adjP.unit.app G := by
  have h1 : (L.mapIso (e.app M) ≪≫ asIso (adj.counit.app M)).hom = adjP.counit.app M := by
    rw [hP]; rfl
  have e1 := keyX_eq adj e M o
  generalize L.mapIso (e.app M) ≪≫ asIso (adj.counit.app M) = I at h1 e1
  have hn := εi.naturality (I.inv ≫ L.map o.hom)
  simp only [Functor.comp_map, Functor.id_map] at hn
  have e2 : adjP.unit.app (R.obj M) = R.map I.inv := by
    rw [← cancel_mono (R.map I.hom), ← R.map_comp, I.inv_hom_id, R.map_id, h1]
    exact adjP.right_triangle_components M
  have hu := adjP.unit.naturality o.hom
  simp only [Functor.comp_map, Functor.id_map] at hu
  rw [Iso.trans_hom, Functor.mapIso_hom, e1, iL.map_comp, ← R.map_comp, Category.assoc, hn, hu, e2,
    ← R.map_comp, ← R.map_comp, Category.assoc]
  rfl

end Chi

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MBa =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): the closed core of `keyIso` is a base change morphism

* `core2_chi`: `i^*(core2) ≫ ε_i = bcMorSq ≫ R^q(ε_ι)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

/-- Naturality of the counit of `f^* ⊣ f_*`. -/
theorem pullCounit_nat {X Y : Scheme.{0}} (f : X ⟶ Y) {M N : EtSh Λ X} (a : M ⟶ N) :
    (pull f Λ).map ((push f Λ).map a) ≫ (pullAdj f Λ).counit.app N = (pullAdj f Λ).counit.app M ≫ a :=
  (pullAdj f Λ).counit.naturality a

/-- Naturality of `pullIdIso`. -/
theorem pullId_nat {X : Scheme.{0}} {M N : EtSh Λ X} (a : M ⟶ N) :
    (pull (𝟙 X) Λ).map a ≫ (pullIdIso Λ X).hom.app N = (pullIdIso Λ X).hom.app M ≫ a :=
  (pullIdIso Λ X).hom.naturality a

section Core

variable {A A' Z P : Scheme.{0}} (ι : A ⟶ A') [IsClosedImmersion ι] (g' : A' ⟶ P) (g : A ⟶ Z) (i : Z ⟶ P)
  [IsClosedImmersion i] (w : ι ≫ g' = g ≫ i)

theorem coreCell_eq (X : EtSh Λ A) :
    ((pushCompIso Λ g i).hom ≫ (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [w])).inv).app X =
      (sqP ι i g' g w.symm X).inv := by
  rw [NatTrans.comp_app, Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app, sqP, Iso.trans_inv,
    Iso.trans_inv, Iso.symm_inv, eqToIso.inv, Category.assoc]
  rfl

/-- **The counits under the cell of the derived core.** -/
theorem coreCell_counit (X : EtSh Λ A) :
    (pull i Λ).map (sqP ι i g' g w.symm X).inv ≫ (bcCell Λ ι i g' g w.symm).app ((push ι Λ).obj X) ≫
        (push g Λ).map ((pullAdj ι Λ).counit.app X) = (pullAdj i Λ).counit.app ((push g Λ).obj X) := by
  apply ((pullAdj g Λ).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  have h2 := pullCounit_nat g ((pullAdj ι Λ).counit.app X)
  have h3 := bcCell_counit Λ ι i g' g w.symm ((push ι Λ).obj X)
  have h4 := sq_counit ι i g' g w.symm X
  refine (congrArg (fun t => _ ≫ _ ≫ t) h2).trans ?_
  refine (congrArg (fun t => _ ≫ t) ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ _) h3))).trans ?_
  rw [Category.assoc]
  refine (congrArg (fun t => (pull g Λ).map ((pull i Λ).map (sqP ι i g' g w.symm X).inv) ≫ t) h4.symm).trans ?_
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id]
  simp only [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- **The derived closed core, restricted along `i`**. -/
theorem core2_chi (q : ℕ) (Y : EtSh Λ A) :
    (pull i Λ).map (core2 ι g' g i w q Y).hom ≫ (pullAdj i Λ).counit.app (((push g Λ).rightDerived q).obj Y) =
      bcMorSq Λ ι i g' g w.symm q ((push ι Λ).obj Y) ≫
        ((push g Λ).rightDerived q).map ((pullAdj ι Λ).counit.app Y) := by
  have : (push ι Λ ⋙ pull ι Λ).PreservesHomology := inferInstance
  have : (push i Λ ⋙ pull i Λ).PreservesHomology := inferInstance
  refine core_counit_hom (push g Λ) (push g' Λ) (push ι Λ) (push i Λ)
    ((pushCompIso Λ g i).hom ≫ (pushCompIso Λ ι g' ≪≫ eqToIso (by rw [w])).inv) (pull ι Λ) (pull i Λ)
    (bcCell Λ ι i g' g w.symm) (pullAdj ι Λ).counit (pullAdj i Λ).counit (fun X => ?_) q Y
    (core2 ι g' g i w q Y) (core2_inv_eq ι g' g i w q Y)
  rw [coreCell_eq ι g' g i w X]
  exact coreCell_counit ι g' g i w X

end Core

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MB =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): the closed core of `keyIso` is a base change morphism

* `phiC_chi`: `ι^*(phiC) ≫ ε_ι = bcCell(𝟙, ι) ≫ iP_*(pullIdIso)`;
* **`closedGen_chi`**: `i^*(closedGen) ≫ ε_i = bcMorSq ≫ R^q(bcCell(𝟙, ι) ≫ iP_*(pullIdIso))`;
* **`lshSq_id`**: `pullLshSq` of the square `(𝟙, j, j, 𝟙)` is the identity constraint.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

section Phi

variable {N A A' : Scheme.{0}} (iP : N ⟶ A) (ι : A ⟶ A') [IsClosedImmersion ι] (pi : N ⟶ A') (hc : iP ≫ ι = pi)

/-- **The comparison `phiC`, restricted along `ι`.** -/
theorem phiC_chi (M : EtSh Λ N) (w : iP ≫ ι = 𝟙 N ≫ pi) :
    (pull ι Λ).map (phiC iP ι pi hc M).hom ≫ (pullAdj ι Λ).counit.app ((push iP Λ).obj M) =
      (bcCell Λ (𝟙 N) ι pi iP w).app M ≫ (push iP Λ).map ((pullIdIso Λ N).hom.app M) := by
  subst hc
  have e0 : (phiC iP ι (iP ≫ ι) rfl M).hom = (pushCompIso Λ iP ι).inv.app M := Category.id_comp _
  rw [e0]
  apply ((pullAdj iP Λ).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  have h1 := pullComp_counit' iP ι M
  have h2 := pullCounit_nat (M := (pull (𝟙 N) Λ).obj M) (N := M) iP ((pullIdIso Λ N).hom.app M)
  have h3 := bcCell_counit Λ (𝟙 N) ι (iP ≫ ι) iP w M
  have h4 := pullId_nat (M := (pull (iP ≫ ι) Λ).obj ((push (iP ≫ ι) Λ).obj M)) (N := M)
    ((pullAdj (iP ≫ ι) Λ).counit.app M)
  have h5 : (pullCongr Λ w).hom.app ((push (iP ≫ ι) Λ).obj M) ≫
      (pullCompIso Λ (𝟙 N) (iP ≫ ι)).hom.app ((push (iP ≫ ι) Λ).obj M) ≫
      (pullIdIso Λ N).hom.app ((pull (iP ≫ ι) Λ).obj ((push (iP ≫ ι) Λ).obj M)) = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans (pullIdIso_left (iP ≫ ι) ((push (iP ≫ ι) Λ).obj M))
  refine h1.trans ?_
  rw [h2, reassoc_of% h3, h4, sqQ_hom_app, Category.assoc, Category.assoc, reassoc_of% h5]

end Phi

section Gen

end Gen

section Lsh

variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]

theorem sqQ_id' (w : 𝟙 U ≫ j = j ≫ 𝟙 X) (M : EtSh Λ X) : (Mate.sqQ j j (𝟙 X) (𝟙 U) w).hom.app M ≫
    (pull j Λ).map ((pullIdIso Λ X).hom.app M) = (pullIdIso Λ U).hom.app ((pull j Λ).obj M) :=
  RamanujanPetersson.EtArithC1.sqQ_id j w M

/-- **`pullLshSq` of the identity square is the identity constraint.** -/
theorem lshSq_id (sq : IsPullback (𝟙 U) j j (𝟙 X)) (F : EtSh Λ U) :
    (pullLshSq sq F).hom ≫ (lsh j Λ).map ((pullIdIso Λ U).hom.app F) = (pullIdIso Λ X).hom.app ((lsh j Λ).obj F) := by
  rw [← cancel_epi (pullLshSq sq F).inv, Iso.inv_hom_id_assoc, pullLshSq_inv_eq]
  apply ((lshPullAdj j Λ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp]
  have h1 := RamanujanPetersson.EtArithP.unit_lshCell j (𝟙 X) (𝟙 U) j sq.w F
  have h2 := sqQ_id' j sq.w ((lsh j Λ).obj F)
  have h3 := pullId_nat (M := F) (N := (pull j Λ).obj ((lsh j Λ).obj F)) ((lshPullAdj j Λ).unit.app F)
  have h4 := (lshPullAdj j Λ).unit.naturality ((pullIdIso Λ U).hom.app F)
  simp only [Functor.id_map, Functor.comp_map] at h4
  rw [← reassoc_of% h1, h2, h3]
  exact h4.symm

end Lsh

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MEac =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): `closedGen` as a base change morphism

`extU_open`, `extU_closed`, **`bcU_closed`**: at `gX = 𝟙`, `gZ = 𝟙` the data of `bcU_bcS` is the closed part `closedGen`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

variable {Λ : Type} [CommRing Λ]

section Closed

variable {X N P' P B' B : Scheme.{0}} (gP : P' ⟶ P) [IsClosedImmersion gP] (gB : B' ⟶ B) [IsClosedImmersion gB]
  (j : X ⟶ N) [IsOpenImmersion j] (i : N ⟶ P) [IsClosedImmersion i] (g : P ⟶ B)
  (i' : N ⟶ P') [IsClosedImmersion i'] (g' : P' ⟶ B')
  (sqj : IsPullback (𝟙 X) j j (𝟙 N)) (sqi : IsPullback (𝟙 N) i' i gP) (hc : i' ≫ gP = i) (hw : gP ≫ g = g' ≫ gB)

theorem extU_open {X Z' Z P' P : Scheme.{0}} (gZ : Z' ⟶ Z) (gP : P' ⟶ P)
    (j : X ⟶ Z) [Etale j] (i : Z ⟶ P) [IsClosedImmersion i]
    (j' : X ⟶ Z') [Etale j'] (i' : Z' ⟶ P') [IsClosedImmersion i']
    (sqj : IsPullback (𝟙 X) j' j gZ) (sqi : IsPullback gZ i' i gP) (F : EtSh Λ X) :
    (bcCell Λ gZ gP i i' sqi.w.symm).app ((lsh j Λ).obj F) ≫
        (push i' Λ).map ((pullLshSq sqj F).hom ≫ (lsh j' Λ).map (Y := F) ((pullIdIso Λ X).hom.app F)) =
      extU (𝟙 X) rfl gZ gP j i j' i' sqj sqi F := by
  rw [extU_def, pullPushSq_hom_eq, idE_rfl]

theorem extU_closed (F : EtSh Λ X) :
    (bcCell Λ (𝟙 N) gP i i' sqi.w.symm).app ((lsh j Λ).obj F) ≫
        (push i' Λ).map (Y := (lsh j Λ).obj F) ((pullIdIso Λ N).hom.app ((lsh j Λ).obj F)) =
      extU (𝟙 X) rfl (𝟙 N) gP j i j i' sqj sqi F := by
  rw [← extU_open, lshSq_id j sqj F]

end Closed

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MEb =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): the closed part of `keyIso` as a base change morphism

* `cptP c0 d`, `cptZ c0 d`: the compactification of `X0 ×_S Y` over `d.P` and over `d.Z`;
* `sqKZ`, `sqKY`, `sqK`: the cartesian morphisms `c0.baseChange g → cptZ → cptP` over `d.j`, `d.i`;
* **`closedKey_chi`**: the closed part of `keyIso` is a base change morphism.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

section Geo

variable {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- `c0.prod d` as a compactification over `d.P`. -/
def cptP : Cpt (pullback.snd f0 g ≫ d.j ≫ d.i) where
  P := pullback c0.fbar d.fbar
  Z := pullback (c0.i ≫ c0.fbar) (d.i ≫ d.fbar)
  j := prodJ c0 d
  i := prodI c0 d
  fbar := pullback.snd c0.fbar d.fbar
  isOpenImmersion_j := inferInstance
  isClosedImmersion_i := inferInstance
  isProper_fbar := inferInstance
  comm := by rw [prodI_snd, prodJ_snd_assoc]

/-- The compactification of `X0 ×_S Y` over `d.Z`. -/
def cptZ : Cpt (pullback.snd f0 g ≫ d.j) where
  P := pullback c0.fbar (d.i ≫ d.fbar)
  Z := pullback (c0.i ≫ c0.fbar) (d.i ≫ d.fbar)
  j := prodJ c0 d
  i := iP c0 d
  fbar := prZ c0 d
  isOpenImmersion_j := inferInstance
  isClosedImmersion_i := inferInstance
  isProper_fbar := inferInstance
  comm := by rw [iP_snd, prodJ_snd]

/-- `cptZ → cptP` over `d.i`. -/
def sqKZ : CptSq (cptZ c0 d) (cptP c0 d) d.i where
  gX := 𝟙 _
  gZ := 𝟙 _
  gP := iD c0 d
  pbj := IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
  pbi := IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans (iP_comp c0 d).symm⟩
  hf := (iD_snd c0 d).symm

/-- `c0.baseChange g → cptZ` over `d.j`. -/
def sqKY : CptSq (c0.baseChange g) (cptZ c0 d) d.j where
  gX := 𝟙 _
  gZ := mapJ d (c0.i ≫ c0.fbar)
  gP := mapJ d c0.fbar
  pbj := lsqX c0 d
  pbi := lsqZ c0 d
  hf := (lsqP c0 d).w.symm

/-- `c0.baseChange g → cptP` over `d.j ≫ d.i`. -/
def sqK : CptSq (c0.baseChange g) (cptP c0 d) (d.j ≫ d.i) := (sqKZ c0 d).comp (sqKY c0 d)

theorem sqKZ_gX : (sqKZ c0 d).gX = 𝟙 _ := rfl

theorem sqKY_gX : (sqKY c0 d).gX = 𝟙 _ := rfl

theorem sqK_gX : (sqK c0 d).gX = 𝟙 _ := Category.comp_id _

end Geo

section Chi

end Chi

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MEd =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): pasting of `bcS` without the identity constraints

* **`bcS_paste_id`**: pasting of `bcS` for cartesian morphisms that are the identity on the sources.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

/-- Algebra of `bcS_paste_id`. -/
theorem pasteK_alg {B C D : Type*} [Category B] [Category C] [Category D] (J : B ⥤ C) (R' : D ⥤ C) {A0 : C}
    {B0 B1 B2 : B} {N1 N2 N3 M : D} (pc : A0 ⟶ J.obj B0) (a : B0 ⟶ B1) (r : B1 ⟶ B2)
    (b2 : J.obj B2 ⟶ R'.obj N2) (b1 : J.obj B1 ⟶ R'.obj N1) (x : N1 ⟶ N2) (hn : J.map r ≫ b2 = b1 ≫ R'.map x)
    (y : N2 ⟶ N3) (w : A0 ⟶ R'.obj M) (z : M ⟶ N1) (H : pc ≫ J.map a ≫ b1 = w ≫ R'.map z) (t : M ⟶ N3)
    (ht : z ≫ x ≫ y = t) : pc ≫ J.map (a ≫ r) ≫ b2 ≫ R'.map y = w ≫ R'.map t := by
  subst ht
  rw [J.map_comp, Category.assoc, reassoc_of% hn, reassoc_of% H, R'.map_comp, R'.map_comp]

section Gen

variable {Λ : Type} [CommRing Λ]

theorem idE_comp3_aux {X : Scheme.{0}} (u₂ u₁ u : X ⟶ X) (h : u = u₂ ≫ u₁) (h1 : u₁ = 𝟙 X) (h2 : u₂ = 𝟙 X)
    (hu : u = 𝟙 X) (F : EtSh Λ X) (c : pull u Λ ≅ pull u₁ Λ ⋙ pull u₂ Λ) (hc : c = pullCompIso' Λ u₂ u₁ u h)
    (a1 : pull u₁ Λ ≅ 𝟭 (EtSh Λ X)) (ha1 : a1 = idE Λ u₁ h1) (a2 : pull u₂ Λ ≅ 𝟭 (EtSh Λ X))
    (ha2 : a2 = idE Λ u₂ h2) (i : pull u Λ ≅ 𝟭 (EtSh Λ X)) (hi : i = idE Λ u hu) :
    c.hom.app F ≫ (pull u₂ Λ).map (a1.hom.app F) ≫ a2.hom.app F = i.hom.app F := by
  subst h1 h2
  have e1 : a1 = pullIdIso Λ X := ha1.trans idE_rfl
  have e2 : a2 = pullIdIso Λ X := ha2.trans idE_rfl
  clear ha1 ha2
  subst e1 e2
  exact idE_comp_aux u h hu F c hc i hi

theorem idE_comp3 {X : Scheme.{0}} (u₂ u₁ u : X ⟶ X) (h : u = u₂ ≫ u₁) (h1 : u₁ = 𝟙 X) (h2 : u₂ = 𝟙 X)
    (hu : u = 𝟙 X) (F : EtSh Λ X) :
    (pullCompIso' Λ u₂ u₁ u h).hom.app F ≫ (pull u₂ Λ).map ((idE Λ u₁ h1).hom.app F) ≫ (idE Λ u₂ h2).hom.app F =
      (idE Λ u hu).hom.app F :=
  idE_comp3_aux u₂ u₁ u h h1 h2 hu F _ rfl _ rfl _ rfl _ rfl

end Gen

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MF =====
section

/-!
# S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso`

* `sqKP q1 q2 : CptSq (cptP c0' d') (cptP c0 d) q2.gP` for `q1 : CptSq c0' c0 h`, `q2 : CptSq d' d h`;
* **`keyIso_bc`**: `keyIso` commutes with base change.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.Mate RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA

variable {S S' X0 X0' Y Y' : Scheme.{0}} {f0 : X0 ⟶ S} {f0' : X0' ⟶ S'} {g : Y ⟶ S} {g' : Y' ⟶ S'}
  {c0 : Cpt f0} {c0' : Cpt f0'} {d : Cpt g} {d' : Cpt g'} {h : S' ⟶ S}

section Geo

end Geo

variable (q1 : CptSq c0' c0 h) (q2 : CptSq d' d h)

theorem sqKP_hB : (d'.j ≫ d'.i) ≫ q2.gP = q2.gX ≫ d.j ≫ d.i := by
  rw [Category.assoc, ← q2.pbi.w, ← reassoc_of% q2.pbj.w]

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DC =====
section

/-!
# S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal

For a cartesian morphism `q : CptSq c' c gB` and `qq := q.prod q`:
* the atomic instances `etale_cj`, `etale_ccj`, ... of `Def_RP_EtCupA_Diag` are local instances here, so all
  statements carry the instance terms of `diagP`'s body;
* `ext_map_eq`, `app_ext_obj`, `extPA_hom`: `rfl` normal forms of `Cpt.ext` and `Cpt.extPushAlongIso`;
* `diagP_ext`: `diagP ≫ extPushAlongIso.hom` in the `pasteP` shape;
* `extS_hom_app'`: `extS` through `bcCell` (`pullPushSq_hom_eq`);
* `wdP q : dP c' ≫ qq.gP = q.gP ≫ dP c`, `wdZ q`, `hdg q : q.gX ≫ dg f = dg f' ≫ qq.gX`;
* **`diagC_norm`**: the base change identity of the restriction to the diagonal in `pasteP` normal form, from
  `pasteP` with the `Z`-level cube `cubeZu_gen`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

section Ext

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable {X' B' : Scheme.{u}} {f' : X' ⟶ B'} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}

/-- `extS` through `bcCell`, for ANY instance terms `i₁`, `j₁` (the proof substitutes the terms of
`CptSq.extS_hom_app`, so the kernel only meets syntactically equal terms). -/
theorem extS_hom_app' [i₁ : Etale c.j] [j₁ : Etale c'.j] (q : CptSq c' c gB) (F : EtSh Λ X) :
    (q.extS Λ).hom.app F =
      (bcCell Λ q.gZ q.gP c.i c'.i q.pbi.w.symm).app ((lsh c.j Λ).obj F) ≫
        (push c'.i Λ).map (pullLshSq q.pbj F).hom := by
  obtain rfl : i₁ = @Etale.instOfIsOpenImmersion _ _ c.j _ := rfl
  obtain rfl : j₁ = @Etale.instOfIsOpenImmersion _ _ c'.j _ := rfl
  rw [CptSq.extS_hom_app, pullPushSq_hom_eq]

end Ext

section DC

end DC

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

variable (Λ) in
/-- `a^* b^* F ≅ F` for `a ≫ b = 𝟙`. -/
def secId {X P : Scheme.{0}} (a : X ⟶ P) (b : P ⟶ X) (h : 𝟙 X = a ≫ b) : pull b Λ ⋙ pull a Λ ≅ 𝟭 (EtSh Λ X) :=
  (pullCompIso' Λ a b (𝟙 X) h).symm ≪≫ pullIdIso Λ X

theorem secId_hom_app {X P : Scheme.{0}} (a : X ⟶ P) (b : P ⟶ X) (h : 𝟙 X = a ≫ b) (F : EtSh Λ X) :
    (secId Λ a b h).hom.app F = (pullCompIso' Λ a b (𝟙 X) h).inv.app F ≫ (pullIdIso Λ X).hom.app F := rfl

theorem secBc_alg {C D : Type*} [Category C] [Category D] (R' : D ⥤ C) {A0 A1 A2 : C} {N N' : D} (pc : A0 ≅ A1)
    (b : A1 ⟶ A2) (b2 : A2 ⟶ R'.obj N) (b0 : A0 ⟶ R'.obj N') (pd : N' ≅ N) (H : pc.hom ≫ b ≫ b2 = b0 ≫ R'.map pd.hom)
    {N0 : D} (i : N' ⟶ N0) (j : A0 ⟶ R'.obj N0) (h1 : b0 ≫ R'.map i = j) :
    b ≫ b2 ≫ R'.map (pd.inv ≫ i) = pc.inv ≫ j := by
  rw [← h1, Iso.eq_inv_comp, reassoc_of% H, ← R'.map_comp, Iso.hom_inv_id_assoc]

theorem secId_idE_nt {X P : Scheme.{0}} (a : X ⟶ P) (b : P ⟶ X) (u : X ⟶ X) (hu : u = 𝟙 X) (h : u = a ≫ b) :
    (pullCompIso' Λ a b u h).inv ≫ (idE Λ u hu).hom = (secId Λ a b (hu.symm.trans h)).hom := by
  subst hu
  rw [idE_rfl]
  rfl

theorem secId_idE {X P : Scheme.{0}} (a : X ⟶ P) (b : P ⟶ X) (u : X ⟶ X) (hu : u = 𝟙 X) (h : u = a ≫ b)
    (F : EtSh Λ X) : (pullCompIso' Λ a b u h).inv.app F ≫ (idE Λ u hu).hom.app F =
      (secId Λ a b (hu.symm.trans h)).hom.app F := by
  rw [← NatTrans.comp_app, secId_idE_nt]

section Sec

variable {B S : Scheme.{0}} (gS : S ⟶ B) (σ : B ⟶ S) (hσ : σ ≫ gS = 𝟙 B)

/-- The section `X ⟶ X ×_B S` induced by `σ`. -/
def secL {X : Scheme.{0}} (f : X ⟶ B) : X ⟶ pullback f gS :=
  pullback.lift (𝟙 X) (f ≫ σ) (by rw [Category.id_comp, Category.assoc, hσ, Category.comp_id])

theorem secL_fst {X : Scheme.{0}} (f : X ⟶ B) : secL gS σ hσ f ≫ pullback.fst f gS = 𝟙 X := pullback.lift_fst _ _ _

theorem secL_snd {X : Scheme.{0}} (f : X ⟶ B) : secL gS σ hσ f ≫ pullback.snd f gS = f ≫ σ :=
  pullback.lift_snd _ _ _

theorem secL_map {X Z : Scheme.{0}} {f : X ⟶ B} {h : Z ⟶ B} (j : X ⟶ Z) (hj : j ≫ h = f)
    (J : pullback f gS ⟶ pullback h gS) (hJ1 : J ≫ pullback.fst h gS = pullback.fst f gS ≫ j)
    (hJ2 : J ≫ pullback.snd h gS = pullback.snd f gS) :
    secL gS σ hσ f ≫ J = j ≫ secL gS σ hσ h := by
  apply pullback.hom_ext
  · rw [Category.assoc, hJ1, ← Category.assoc, secL_fst, Category.assoc, secL_fst, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, hJ2, secL_snd, Category.assoc, secL_snd, ← Category.assoc, hj]

theorem isPb_secL {X Z : Scheme.{0}} {f : X ⟶ B} {h : Z ⟶ B} (j : X ⟶ Z) (hj : j ≫ h = f)
    (J : pullback f gS ⟶ pullback h gS) (hJ1 : IsPullback (pullback.fst f gS) J j (pullback.fst h gS))
    (hJ2 : J ≫ pullback.snd h gS = pullback.snd f gS) :
    IsPullback (secL gS σ hσ f) j J (secL gS σ hσ h) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst f gS) (h₂₂ := pullback.fst h gS) (v₁₃ := j) ?_
    (secL_map gS σ hσ j hj J hJ1.w.symm hJ2) hJ1
  rw [secL_fst, secL_fst]
  exact IsPullback.id_horiz j

variable {X : Scheme.{0}} {f : X ⟶ B} (c : Cpt f)

/-- **The section square** `c ⟶ c.baseChange gS` over a section `σ` of `gS`. -/
def secSq : CptSq c (c.baseChange gS) σ where
  gX := secL gS σ hσ f
  gZ := secL gS σ hσ (c.i ≫ c.fbar)
  gP := secL gS σ hσ c.fbar
  pbj := isPb_secL gS σ hσ c.j c.comm _ (isPb_Xc c gS) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
  pbi := isPb_secL gS σ hσ c.i rfl _ (isPb_Zc c gS) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
  hf := (secL_snd gS σ hσ c.fbar).symm

/-- The identity square of `c` in the spelling used by `secSq_bc`. -/
def idSq : CptSq c c (𝟙 B) where
  gX := 𝟙 X
  gZ := 𝟙 c.Z
  gP := 𝟙 c.P
  pbj := IsPullback.id_horiz c.j
  pbi := IsPullback.id_horiz c.i
  hf := (Category.comp_id _).trans (Category.id_comp _).symm

end Sec

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Fa =====
section

/-!
# S4-EtCup-A, STALK (F): base change along a square with cartesian ambient scheme is an isomorphism

* `toBC q`: the morphism `c' ⟶ c.baseChange g` over `S'` induced by `q : CptSq c' c g`;
* **`isIso_bcS_of_pb`**: `q.bcS` is an isomorphism when the square of the ambient proper schemes is cartesian;
* `freeClosedStalks_pull`, `freeClosedStalks_of_iso`: freeness of the closed stalks of a pullback.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA

section ToBC

variable {X' S' X S : Scheme.{0}} {f' : X' ⟶ S'} {f : X ⟶ S} {c' : Cpt f'} {c : Cpt f} {g : S' ⟶ S}

/-- The morphism of compactifications `c' ⟶ c.baseChange g` over `S'` induced by `q`. -/
def toBC (q : CptSq c' c g) : CptSq c' (c.baseChange g) (𝟙 S') where
  gX := pullback.lift q.gX f' q.hX.symm
  gZ := pullback.lift q.gZ (c'.i ≫ c'.fbar) q.hZ.symm
  gP := pullback.lift q.gP c'.fbar q.hf.symm
  pbj := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f g) (h₂₂ := pullback.fst (c.i ≫ c.fbar) g) (v₁₃ := c.j) ?_ ?_
      (isPb_Xc c g)
    · rw [pullback.lift_fst, pullback.lift_fst]
      exact q.pbj
    · apply pullback.hom_ext
      · rw [Category.assoc, ← (isPb_Xc c g).w, pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst]
        exact q.pbj.w
      · have e : (c.baseChange g).j ≫ pullback.snd (c.i ≫ c.fbar) g = pullback.snd f g :=
          (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        rw [Category.assoc, e, pullback.lift_snd, Category.assoc, pullback.lift_snd]
        exact c'.comm'
  pbi := by
    refine IsPullback.of_right (h₁₂ := pullback.fst (c.i ≫ c.fbar) g) (h₂₂ := pullback.fst c.fbar g) (v₁₃ := c.i) ?_ ?_
      (isPb_Zc c g)
    · rw [pullback.lift_fst, pullback.lift_fst]
      exact q.pbi
    · apply pullback.hom_ext
      · rw [Category.assoc, ← (isPb_Zc c g).w, pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst]
        exact q.pbi.w
      · have e : (c.baseChange g).i ≫ pullback.snd c.fbar g = pullback.snd (c.i ≫ c.fbar) g :=
          (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        rw [Category.assoc, e, pullback.lift_snd, Category.assoc, pullback.lift_snd]
  hf := (Category.comp_id _).trans (pullback.lift_snd _ _ _).symm

theorem toBC_gX (q : CptSq c' c g) : (toBC q).gX ≫ pullback.fst f g = q.gX := pullback.lift_fst _ _ _
theorem toBC_gZ (q : CptSq c' c g) : (toBC q).gZ ≫ pullback.fst (c.i ≫ c.fbar) g = q.gZ := pullback.lift_fst _ _ _
theorem toBC_gP (q : CptSq c' c g) : (toBC q).gP ≫ pullback.fst c.fbar g = q.gP := pullback.lift_fst _ _ _

theorem isIso_toBC_gP (q : CptSq c' c g) (hP : IsPullback q.gP c'.fbar c.fbar g) : IsIso (toBC q).gP := by
  have e : (toBC q).gP = hP.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [hP.isoPullback_hom_fst, toBC_gP]
    · rw [hP.isoPullback_hom_snd]
      exact pullback.lift_snd _ _ _
  rw [e]
  infer_instance

end ToBC

theorem isoPaste_alg {C D : Type*} [Category C] [Category D] (R : D ⥤ C) {A A1 A2 : C} {N N' : D} (pc : A ≅ A1)
    (b : A1 ⟶ A2) (b2 : A2 ⟶ R.obj N') (b0 : A ⟶ R.obj N) (pd : N ≅ N') (H : pc.hom ≫ b ≫ b2 = b0 ≫ R.map pd.hom)
    (hb : IsIso b) (hb2 : IsIso b2) : IsIso b0 := by
  have e : b0 = (pc.hom ≫ b ≫ b2) ≫ R.map pd.inv := by
    rw [H, Category.assoc, ← R.map_comp, Iso.hom_inv_id, R.map_id, Category.comp_id]
  rw [e]
  infer_instance

section Free

variable {Λ : Type} [CommRing Λ]

theorem freeClosedStalks_of_iso {Y : Scheme.{0}} {L L' : EtSh Λ Y} (e : L ≅ L') (hL : FreeClosedStalks Λ L) :
    FreeClosedStalks Λ L' := fun y hy => by
  obtain ⟨h1, h2⟩ := hL y hy
  exact ⟨Module.Free.of_equiv (((geomPtAt y).stalkF Λ).mapIso e).toLinearEquiv,
    Module.Finite.equiv (((geomPtAt y).stalkF Λ).mapIso e).toLinearEquiv⟩

variable {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}}
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (k : X ⟶ S) [LocallyOfFiniteType (k ≫ gS)]

include gS in
/-- A copy of `FourierB.freeClosedStalks_pull` (with shallow imports). -/
theorem freeClosedStalks_pull {L : EtSh Λ S} (hL : FreeClosedStalks Λ L) : FreeClosedStalks Λ ((pull k Λ).obj L) :=
  fun y hy => by
    obtain ⟨h1, h2⟩ := hL (k y) (isClosed_image_closed gS k y hy)
    exact ⟨Module.Free.of_equiv (stalkPullClosedIso Λ gS k y hy L).toLinearEquiv.symm,
      Module.Finite.equiv (stalkPullClosedIso Λ gS k y hy L).toLinearEquiv.symm⟩

end Free

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Tc =====
section

/-!
# S4-EtCup-A, STALK (T): the forget map of an open compactification under base change

* `openSq`: a cartesian morphism into `c` factoring through an open `ι` gives one into `openCpt c ι`;
* `openSq_ext`: the forget map of `ext` commutes with `extS`;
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
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtPD2A

theorem sqFlip_alg {C : Type*} [Category C] {A A' B B' : C} (L2 : A ≅ A') (L1 : B ≅ B') (W : A ⟶ B) (P : A' ⟶ B')
    (h : L2.inv ≫ W = P ≫ L1.inv) : W ≫ L1.hom = L2.hom ≫ P := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem openExt_alg {Z Z' P P' : Type*} [Category Z] [Category Z'] [Category P] [Category P'] (I : Z ⥤ P)
    (I' : Z' ⥤ P') (GP : P ⥤ P') (GZ : Z ⥤ Z') {M N : Z} (w : M ⟶ N) (bM : GP.obj (I.obj M) ⟶ I'.obj (GZ.obj M))
    (bN : GP.obj (I.obj N) ⟶ I'.obj (GZ.obj N)) (hb : GP.map (I.map w) ≫ bN = bM ≫ I'.map (GZ.map w))
    {M' N' : Z'} (lN : GZ.obj N ⟶ N') (lM : GZ.obj M ⟶ M') (r : M' ⟶ N') (h : GZ.map w ≫ lN = lM ≫ r) :
    GP.map (I.map w) ≫ bN ≫ I'.map lN = (bM ≫ I'.map lM) ≫ I'.map r := by
  rw [reassoc_of% hb, ← I'.map_comp, h, I'.map_comp, Category.assoc]

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable {Λ : Type} [CommRing Λ]

section Z

end Z

theorem isPb_open {X' Z' X Z U : Scheme.{0}} {gX : X' ⟶ X} {j' : X' ⟶ Z'} {j : X ⟶ Z} {gZ : Z' ⟶ Z}
    (sq : IsPullback gX j' j gZ) (ι : U ⟶ X) [Mono ι] (k : X' ⟶ U) (hk : gX = k ≫ ι) :
    IsPullback k j' (ι ≫ j) gZ := by
  subst hk
  exact IsPullback.of_isLimit' ⟨by rw [← sq.w, Category.assoc]⟩ (PullbackCone.IsLimit.mk _
    (fun s => sq.lift (s.fst ≫ ι) s.snd (by rw [Category.assoc, s.condition]))
    (fun s => by rw [← cancel_mono ι, Category.assoc, sq.lift_fst])
    (fun s => sq.lift_snd _ _ _)
    (fun s m h1 h2 => sq.hom_ext (by rw [sq.lift_fst, ← h1, Category.assoc]) (by rw [sq.lift_snd, h2])))

variable {X' B' X B U : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB) (ι : U ⟶ X) [IsOpenImmersion ι] (k : X' ⟶ U) (hk : q.gX = k ≫ ι)

/-- **The factorisation of a cartesian morphism through an open.** -/
def openSq : CptSq c' (openCpt c ι) gB where
  gX := k
  gZ := q.gZ
  gP := q.gP
  pbj := isPb_open q.pbj ι k hk
  pbi := q.pbi
  hf := q.hf

theorem openSq_gX : (openSq q ι k hk).gX = k := rfl

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Rel =====
section

/-!
# S4-EtCup-A, part 4: the relative cup pairing for relative curves with fibres in `A^1`

Setting of S4-EtPD2-A: `f := ι ≫ pr : U ⟶ S` for an open `ι : U ⟶ A^1 ×_K S`, compactified by
`cU K gS ι := openCpt (A1.cptOver K gS) ι` (a tower compactification, `hcU`).
* `trTw : R^2 f_! Λ ⟶ Λ(-1)`: `R^2 f_!(Λ ≅ Λ(1))`, the trace `trOpen : R^2 f_! Λ(1) ⟶ Λ` and `Λ ≅ Λ(-1)`
  (both trivialisations at `zetaL`; the composite does not depend on the root of unity);
* **`cupRel F … : R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ Λ(-1)`** `:= trTw ∘ R^2 f_!(evU ∘ diagTens) ∘ diagRes ∘ ext11`
  (`cupG` of part 3 with `tr := trTw`);
* **`a4map : R^1 f_!(F^∨) ⟶ Hom(R^1 f_! F, Λ(-1))`**, its adjoint, with `a4map_spec`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPD2A RamanujanPetersson.EtLpsi

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]

/-- The compactification of `f = ι ≫ pr : U ⟶ S` (S4-EtPD2-A). -/
abbrev cU : Cpt (ι ≫ pullback.snd (A1.toSpecK K) gS) := openCpt (A1.cptOver K gS) ι

omit [IsAlgClosed K] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType gS] in
theorem hcU : C2.IsTower K gS (cU K gS ι).fbar := C2.isTower_A1Over K gS

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Tf =====
section

/-!
# S4-EtCup-A, STALK (T): the trace of `A^1 × S ⟶ S` at a rational point

* `stSq`: the cartesian morphism from the compactification of `A^1_K` into the one of `ι ≫ pr : U ⟶ S` over a section
  `σ : Spec K ⟶ S` of `gS` (for a factorisation `k` of the fibre through `ι`);
* `trTw_eq`, `trA_eq`: the traces unfolded once (each unfolding costs the kernel several seconds under a composition);
* **`trTw_stalk`**: `σ^*` of the relative trace `R^2 f_! Λ ⟶ Λ(-1)` is the absolute trace.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) {U : Scheme.{0}}
  (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι] (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
  (k : A1 K ⟶ U) (hk : secL gS σ hσ (A1.toSpecK K) = k ≫ ι)

/-- **The fibre square at a rational point**: `A^1_K ⟶ U` over `σ : Spec K ⟶ S`, with compactifications. -/
def stSq : CptSq (A1.cpt K) (cU K gS ι) σ := openSq (secSq gS σ hσ (A1.cpt K)) ι k hk

theorem stSq_gX : (stSq K gS ι σ hσ k hk).gX = k := rfl

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS]

theorem map_comp_eq {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {X Y : C} {Z : D} {u u' : X ⟶ Y} (h : u = u')
    (w : G.obj Y ⟶ Z) {t : G.obj X ⟶ Z} (H : G.map u' ≫ w = t) : G.map u ≫ w = t := by
  subst h; exact H

theorem comp3_tail {C : Type*} [Category C] {X Y Z W : C} {a : X ⟶ Y} {b : Y ⟶ Z} {u u' : Z ⟶ W} (h : u = u')
    {t : X ⟶ W} (H : t = a ≫ b ≫ u') : t = a ≫ b ≫ u := by
  subst h; exact H

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Fc =====
section

/-!
# S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**

* `cupG_bc`: the cup pairing `R^1 f_! F ⊗ R^1 f_! F^∨ ⟶ T` commutes with base change (through `dualCmp`);
* `isPb_stSq`, `isIso_bcS_stSq`: the base change maps of the fibre square `stSq` are isomorphisms;
* **`cupRel_stalk`**: `σ^*(cupRel F)` is `cupAbs (k^*F)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A
  RamanujanPetersson.EtArithA

theorem stalk_alg {C : Type*} [Category C] [MonoidalCategory C] {P A A' B B' B'' T : C} (t : P ⟶ A ⊗ B)
    (b1 : A ⟶ A') (b2 : B ⟶ B') (d : B' ⟶ B'') (c'' : A' ⊗ B'' ⟶ T) (c0 c1 : A' ⊗ B' ⟶ T)
    (h1 : (A' ◁ d) ≫ c'' = c0) (h2 : c0 = c1) (r : P ⟶ T) (h3 : (t ≫ (b1 ⊗ₘ b2)) ≫ c1 = r) :
    (t ≫ (b1 ⊗ₘ (b2 ≫ d))) ≫ c'' = r := by
  rw [← h3, ← h2, ← h1, ← tensorHom_comp_whiskerLeft, Category.assoc, Category.assoc, Category.assoc]

section Gen

end Gen

section Fib

theorem isPb_secL_base {B S X : Scheme.{0}} (gS : S ⟶ B) (σ : B ⟶ S) (hσ : σ ≫ gS = 𝟙 B) (f : X ⟶ B) :
    IsPullback (secL gS σ hσ f) f (pullback.snd f gS) σ := by
  refine IsPullback.of_right (h₁₂ := pullback.fst f gS) (h₂₂ := gS) (v₁₃ := f) ?_ (secL_snd gS σ hσ f)
    (IsPullback.of_hasPullback f gS)
  rw [secL_fst, hσ]
  exact IsPullback.id_horiz f

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) {U : Scheme.{0}}
  (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι] (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
  (k : A1 K ⟶ U) (hk : secL gS σ hσ (A1.toSpecK K) = k ≫ ι)

/-- The square of the ambient proper schemes of `stSq` is cartesian. -/
theorem isPb_stSq : IsPullback (stSq K gS ι σ hσ k hk).gP (A1.cpt K).fbar (cU K gS ι).fbar σ :=
  isPb_secL_base gS σ hσ (A1.cpt K).fbar

include hσ hk in
theorem k_comp : k ≫ (ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS = A1.toSpecK K := by
  rw [Category.assoc, ← Category.assoc k ι, ← hk, ← Category.assoc, secL_snd, Category.assoc, hσ, Category.comp_id]

end Fib

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Ge =====
section

/-!
# S4-EtCup-A, STALK: the consumer form

For `F` lisse with finite projective values on `U ⊆ A^1 × S`, a section `σ : Spec K ⟶ S` of `gS` and the fibre
`k : A^1_K ⟶ U` over `σ`, with `q = stSq .. : CptSq (A1.cpt K) (cU K gS ι) σ` (its `gX` is `k`):
* `q.isoS : σ^* R^n f_! F ≅ H^n_c(A^1_K, k^*F)` and `q.dualIsoS : σ^* R^n f_!(F^∨) ≅ H^n_c(A^1_K, (k^*F)^∨)`
  (invertibility: `isIso_bcS_stSq`, `isIso_dualCmp`);
* **`cupRel_stalk_lisse`**: through these isomorphisms `σ^*(cupRel F)` is the absolute cup pairing `cupAbs (k^*F)`.

`isoS`, `dualIsoS` are stated for a general `CptSq`: a `def` at `stSq` would abstract the `HasPullback` proof inside
`cU K gS ι` into a `_proof_1` constant, and the kernel then unfolds the compositions of schemes (10 s per comparison).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A
  RamanujanPetersson.EtArithA

namespace CptSq

variable {Λ : Type} [CommRing Λ] {X' B' X B : Scheme.{0}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f}
  {gB : B' ⟶ B} (q : CptSq c' c gB) (n : ℕ) (F : EtSh Λ X)

/-- The isomorphism `gB^* R^n f_! F ≅ R^n f'_! (gX^* F)` of an invertible base change map. -/
def isoS (h : IsIso ((q.bcS Λ n).app F)) :
    (pull gB Λ).obj ((c.Rshriek Λ n).obj F) ≅ (c'.Rshriek Λ n).obj ((pull q.gX Λ).obj F) :=
  @asIso _ _ _ _ ((q.bcS Λ n).app F) h

theorem isoS_hom (h : IsIso ((q.bcS Λ n).app F)) : (q.isoS n F h).hom = (q.bcS Λ n).app F := rfl

end CptSq

attribute [local instance 2000] Etale.instOfIsOpenImmersion

end RamanujanPetersson.EtCupA

end

end


