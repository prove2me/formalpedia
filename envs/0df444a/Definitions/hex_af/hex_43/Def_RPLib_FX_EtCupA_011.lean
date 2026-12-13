-- Prove2me | Definitions.hex_af.hex_43.Def_RPLib_FX_EtCupA_011
-- name    : RPLib_FX_EtCupA_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:29:05.821343+00:00
-- url     : https://prove2.me/theorems/af43c193-aa9f-5eb5-bd6b-8a487c7b83b8
-- title:
--   The relative cup pairing of an open curve over a base, library file 011
-- statement:
--   File 011 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_MHk0`: S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`
--   * `S4.Def_RP_EtCupA_MHk`: S4-EtCup-A, STALK (K3, part 2): **`keyIso_bcP`**, base change of `keyIso` in the form needed by `relLeray_sqT`,
--   * `S4.Def_RP_EtCupA_Te`: S4-EtCup-A, STALK (T): the traces under base change along a section
--   * `S4.Def_RP_EtCupA_Tf1`: S4-EtCup-A, STALK (T, part 1): the trace `A1.rTr` is the base change of `A1.rTrK` (`rTr_bc`)
--   * `S4.Def_RP_EtCupA_K6c`: S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_a8.hex_ba.Def_RPLib_FX_EtPBCC3_026

/-!
# The relative cup pairing of an open curve over a base, library file 011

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

* `S4.Def_RP_EtCupA_MHk0`: S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`
* `S4.Def_RP_EtCupA_MHk`: S4-EtCup-A, STALK (K3, part 2): **`keyIso_bcP`**, base change of `keyIso` in the form needed by `relLeray_sqT`,
* `S4.Def_RP_EtCupA_Te`: S4-EtCup-A, STALK (T): the traces under base change along a section
* `S4.Def_RP_EtCupA_Tf1`: S4-EtCup-A, STALK (T, part 1): the trace `A1.rTr` is the base change of `A1.rTrK` (`rTr_bc`)
* `S4.Def_RP_EtCupA_K6c`: S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_MHk0 =====
section

/-!
# S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`

* `fin_heq`: an identity of composites, with every object in two spellings;
* `keyP`: `keyIso` with its source spelled with `prodPr`;
* `sqKP_tail`, `midBc`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

section KeyP

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (n : ℕ) (F : EtSh Λ (pullback f0 g))

/-- `keyIso` with its source spelled with `prodPr` (with `keyIso` itself, every type check of `relLerayIso` unfolds
`rightDerived`, 4 s each). -/
def keyP : ((push (prodPr c0 d) Λ).rightDerived n).obj (((c0.prod d).ext Λ).obj F) ≅
    (d.ext Λ).obj (((c0.baseChange g).Rshriek Λ n).obj F) :=
  keyIso c0 d gZ hP n F

theorem keyP_heq : HEq (keyP c0 d gZ hP n F) (keyIso c0 d gZ hP n F) := HEq.rfl

end KeyP

section Geo

end Geo

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_MHk =====
section

/-!
# S4-EtCup-A, STALK (K3, part 2): **`keyIso_bcP`**, base change of `keyIso` in the form needed by `relLeray_sqT`,
and **`relLerayIso_heq`**: `relLerayIso` unfolded, with `keyP`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray

section Iso

variable {Λ : Type} [CommRing Λ] {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
  {K : Type} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (F : EtSh Λ (pullback f0 g))
  (hF : ∀ q : ℕ, q ≠ 1 → IsZero (((c0.baseChange g).Rshriek Λ q).obj F))

variable (Λ) in
/-- `pushCompIso` for the product compactification. -/
def prodE : push (c0.prod d).fbar Λ ≅ push (prodPr c0 d) Λ ⋙ push d.fbar Λ :=
  (pushCompIso Λ (prodPr c0 d) d.fbar).symm

theorem relLerayIso_heq [PreservesFiniteLimits (push (prodPr c0 d) Λ)] [PreservesFiniteLimits (push d.fbar Λ)]
    [(push (prodPr c0 d) Λ).PreservesInjectiveObjects] (m : ℕ) :
    HEq (relLerayIso c0 d gZ hP F 1 hF (m + 1))
      ((rderIso (prodE Λ c0 d) (m + 1 + 1)).app (((c0.prod d).ext Λ).obj F) ≪≫
        relRowIso (push (prodPr c0 d) Λ) (push d.fbar Λ) 1 (((c0.prod d).ext Λ).obj F)
          (isZero_rderPr c0 d gZ hP F 1 hF) (m + 1) ≪≫
        ((push d.fbar Λ).rightDerived (m + 1)).mapIso (keyP c0 d gZ hP 1 F)) := HEq.rfl

end Iso

section Geo

end Geo

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Te =====
section

/-!
# S4-EtCup-A, STALK (T): the traces under base change along a section

`σ` a section of `gS`, `q₁` over `gS`, `q₂` over `σ`, `q` an identity square (all variables); `rO` the trace of the big
compactification obtained from `r` by base change along `q₁`:

* `trO_sec`: `σ^* rO` is `r`;
* `trU_sec`: the same for the open compactification `openCpt c' ι`;
* **`trTw_sec`**: the same for the traces into `Λ(-1)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtLeray

section Alg

variable {A B P S : Type*} [Category A] [Category B] [Category P] [Category S]

theorem trO_alg (GS : B ⥤ S) (Sg : S ⥤ B) (R : A ⥤ B) (RO : P ⥤ S) (G1 : A ⥤ P) (G2 : P ⥤ A) {M : A} {N : P}
    (b1 : GS.obj (R.obj M) ⟶ RO.obj (G1.obj M)) [IsIso b1] (b2 : RO ⋙ Sg ⟶ G2 ⋙ R) (sB : GS ⋙ Sg ⟶ 𝟭 B)
    (sA : G1 ⋙ G2 ⟶ 𝟭 A) (hP : Sg.map b1 ≫ b2.app (G1.obj M) ≫ R.map (sA.app M) = sB.app (R.obj M))
    (tG : G1.obj M ⟶ N) [IsIso tG] (tA : G2.obj N ⟶ M) (ht : sA.app M = G2.map tG ≫ tA) {uB : B} {uS : S}
    (r : R.obj M ⟶ uB) (pS : GS.obj uB ⟶ uS) (pσ : Sg.obj uS ⟶ uB) (hu : Sg.map pS ≫ pσ = sB.app uB)
    (rO : RO.obj N ⟶ uS) (hO : b1 ≫ RO.map tG ≫ rO = GS.map r ≫ pS) :
    Sg.map rO ≫ pσ = b2.app N ≫ R.map tA ≫ r := by
  have h1 : Sg.map (RO.map tG) ≫ b2.app N = b2.app (G1.obj M) ≫ R.map (G2.map tG) := b2.naturality tG
  have h2 : Sg.map (GS.map r) ≫ sB.app uB = sB.app (R.obj M) ≫ r := sB.naturality r
  rw [← cancel_epi (Sg.map (RO.map tG)), ← cancel_epi (Sg.map b1), ← Sg.map_comp_assoc, ← Sg.map_comp_assoc,
    Category.assoc, hO, Sg.map_comp, Category.assoc, hu, h2, ← hP, reassoc_of% h1, ← R.map_comp_assoc, ← ht,
    Category.assoc, Category.assoc]

theorem trU_alg {U : Type*} [Category U] (Sg : S ⥤ B) (R : A ⥤ B) (RO : P ⥤ S) (RU : U ⥤ S) (I : P ⥤ U) (G2 : P ⥤ A)
    (Kk : U ⥤ A) (b2 : RO ⋙ Sg ⟶ G2 ⋙ R) (bU : RU ⋙ Sg ⟶ Kk ⋙ R) (fg : I ⋙ RU ⟶ RO) (pc : I ⋙ Kk ⟶ G2) {N : P}
    (hF : Sg.map (fg.app N) ≫ b2.app N = bU.app (I.obj N) ≫ R.map (pc.app N)) {V : U} {M : A} (tI : I.obj N ≅ V)
    (tA : G2.obj N ⟶ M) (tK : Kk.obj V ⟶ M) (ht : pc.app N ≫ tA = Kk.map tI.hom ≫ tK) {uB : B} {uS : S}
    (r : R.obj M ⟶ uB) (pσ : Sg.obj uS ⟶ uB) (rO : RO.obj N ⟶ uS)
    (hO : Sg.map rO ≫ pσ = b2.app N ≫ R.map tA ≫ r) :
    Sg.map (RU.map tI.inv ≫ fg.app N ≫ rO) ≫ pσ = bU.app V ≫ R.map tK ≫ r := by
  have h1 : Sg.map (RU.map tI.hom) ≫ bU.app V = bU.app (I.obj N) ≫ R.map (Kk.map tI.hom) := bU.naturality tI.hom
  rw [← cancel_epi (Sg.map (RU.map tI.hom)), ← Sg.map_comp_assoc, ← RU.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Sg.map_comp, Category.assoc, hO, reassoc_of% hF, reassoc_of% h1,
    ← R.map_comp_assoc, ht, R.map_comp, Category.assoc]

theorem trTw_alg {U : Type*} [Category U] (Sg : S ⥤ B) (R : A ⥤ B) (RU : U ⥤ S) (Kk : U ⥤ A)
    (bU : RU ⋙ Sg ⟶ Kk ⋙ R) {V uU : U} {M uA : A} {uB tB : B} {uS tS : S} (tU : V ≅ uU) (tK : Kk.obj V ⟶ M)
    (zA : M ≅ uA) (pk : Kk.obj uU ⟶ uA) (hk : Kk.map tU.inv ≫ tK = pk ≫ zA.inv) (r : R.obj M ⟶ uB) (zB : tB ≅ uB)
    (zS : tS ≅ uS) (pσ : Sg.obj uS ⟶ uB) (θ : Sg.obj tS ⟶ tB) (hσ : Sg.map zS.inv ≫ θ = pσ ≫ zB.inv)
    (tr : RU.obj V ⟶ uS) (hT : Sg.map tr ≫ pσ = bU.app V ≫ R.map tK ≫ r) :
    Sg.map (RU.map tU.inv ≫ tr ≫ zS.inv) ≫ θ = bU.app uU ≫ R.map pk ≫ R.map zA.inv ≫ r ≫ zB.inv := by
  have h1 : Sg.map (RU.map tU.inv) ≫ bU.app V = bU.app uU ≫ R.map (Kk.map tU.inv) := bU.naturality tU.inv
  rw [Sg.map_comp, Sg.map_comp, Category.assoc, Category.assoc, hσ, reassoc_of% hT, reassoc_of% h1,
    ← R.map_comp_assoc, hk, R.map_comp, Category.assoc]

end Alg

attribute [local instance 2000] Etale.instOfIsOpenImmersion

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Tf1 =====
section

/-!
# S4-EtCup-A, STALK (T, part 1): the trace `A1.rTr` is the base change of `A1.rTrK` (`rTr_bc`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

/-! KERNEL RULE s18: the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.EtMV

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS]

theorem rTr_alg {B S' : Type*} [Category B] [Category S'] (G : B ⥤ S') {R0 u : B} {R1 R2 v : S'} (t : R2 ≅ R1)
    (b : G.obj R0 ≅ R1) (r : R0 ≅ u) (pu : v ≅ G.obj u) (T : R2 ≅ v) (hT : T = t ≪≫ b.symm ≪≫ G.mapIso r ≪≫ pu.symm)
    (x : G.obj R0 ⟶ R1) (hx : b.hom = x) (y : R1 ⟶ R2) (hy : t.inv = y) : x ≫ y ≫ T.hom = G.map r.hom ≫ pu.inv := by
  subst hx hy hT
  simp

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K6c =====
section

/-!
# S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**

* `diagBox_bc`: the restriction to the diagonal of an external product under base change;
* **`cupGen_bc`**: `cupGen` commutes with base change along a cartesian morphism of compactifications.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.EtMV

theorem diagBox_alg {Q R0 C Q' : Type*} [Category Q] [Category R0] [Category C] [Category Q'] (R2 : Q ⥤ C)
    (R : R0 ⥤ C) (D : Q ⥤ R0) {x x' : Q} (bx : x ⟶ x') {H0 H1 : C} {Y0 : R0} (b : H0 ⟶ R2.obj x)
    (d : R2.obj x ⟶ R.obj (D.obj x)) (d' : R2.obj x' ⟶ R.obj (D.obj x')) (hn : R2.map bx ≫ d' = d ≫ R.map (D.map bx))
    (dg0 : H0 ⟶ H1) (b1 : H1 ⟶ R.obj Y0) (δ : Y0 ⟶ D.obj x) (hd : dg0 ≫ b1 ≫ R.map δ = b ≫ d) :
    (b ≫ R2.map bx) ≫ d' = dg0 ≫ b1 ≫ R.map (δ ≫ D.map bx) := by
  rw [Category.assoc, hn, ← reassoc_of% hd, R.map_comp]

theorem cup_alg {C C' Y Y' : Type*} [Category C] [Category C'] [Category Y] [Category Y'] (H : C ⥤ C') (P : Y ⥤ Y')
    (R : Y ⥤ C) (R' : Y' ⥤ C') (bc : R ⋙ H ⟶ P ⋙ R') {E0 M T : C} {E0' M' T' : C'} (κ : E0 ≅ M) (κ' : E0' ≅ M')
    (t : H.obj M ⟶ M') (b2 : H.obj E0 ⟶ E0') (hκ : H.map κ.hom ≫ t = b2 ≫ κ'.hom) {Y0 U : Y} {Y0' U' : Y'}
    (d : E0 ⟶ R.obj Y0) (d' : E0' ⟶ R'.obj Y0') (δ : P.obj Y0 ⟶ Y0') (hd : b2 ≫ d' = H.map d ≫ bc.app Y0 ≫ R'.map δ)
    (x : Y0 ⟶ U) (x' : Y0' ⟶ U') (u : P.obj U ⟶ U') (hx : P.map x ≫ u = δ ≫ x') (tr : R.obj U ⟶ T)
    (tr' : R'.obj U' ⟶ T') (θ : H.obj T ⟶ T') (htr : H.map tr ≫ θ = bc.app U ≫ R'.map u ≫ tr') :
    t ≫ κ'.inv ≫ d' ≫ R'.map x' ≫ tr' = H.map (κ.inv ≫ d ≫ R.map x ≫ tr) ≫ θ := by
  have hn : H.map (R.map x) ≫ bc.app U = bc.app Y0 ≫ R'.map (P.map x) := bc.naturality x
  have h1 : t ≫ κ'.inv = H.map κ.inv ≫ b2 := by
    rw [Iso.comp_inv_eq, Category.assoc, ← hκ, ← H.map_comp_assoc, Iso.inv_hom_id, H.map_id, Category.id_comp]
  rw [reassoc_of% h1, reassoc_of% hd, ← R'.map_comp_assoc, ← hx, R'.map_comp, Category.assoc, ← reassoc_of% hn,
    ← htr]
  simp only [H.map_comp, Category.assoc]

section Diag

end Diag

end RamanujanPetersson.EtCupA

end

end


