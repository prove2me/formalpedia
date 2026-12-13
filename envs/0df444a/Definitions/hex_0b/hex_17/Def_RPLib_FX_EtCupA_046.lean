-- Prove2me | Definitions.hex_0b.hex_17.Def_RPLib_FX_EtCupA_046
-- name    : RPLib_FX_EtCupA_046
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:51:44.92361+00:00
-- url     : https://prove2.me/theorems/0b1762ab-953c-5e20-991e-11469fa4b5a3
-- title:
--   The relative cup pairing of an open curve over a base, library file 046
-- statement:
--   File 046 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_BcIsoS`: S4-EtCup-A, STALK (K2, L4): `bcIsoBC` is the `bcS` of the base change square
--   * `S4.Def_RP_EtCupA_Fa`: S4-EtCup-A, STALK (F): base change along a square with cartesian ambient scheme is an isomorphism
--   * `S4.Def_RP_EtCupA_Tf1`: S4-EtCup-A, STALK (T, part 1): the trace `A1.rTr` is the base change of `A1.rTrK` (`rTr_bc`)
--   * `S4.Def_RP_EtCupA_Fc`: S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_36.hex_db.Def_RPLib_FX_EtCupA_039
import Definitions.hex_5a.hex_b8.Def_RPLib_FX_EtCupA_041
import Definitions.hex_50.hex_03.Def_RPLib_FX_EtCupA_044

/-!
# The relative cup pairing of an open curve over a base, library file 046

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

* `S4.Def_RP_EtCupA_BcIsoS`: S4-EtCup-A, STALK (K2, L4): `bcIsoBC` is the `bcS` of the base change square
* `S4.Def_RP_EtCupA_Fa`: S4-EtCup-A, STALK (F): base change along a square with cartesian ambient scheme is an isomorphism
* `S4.Def_RP_EtCupA_Tf1`: S4-EtCup-A, STALK (T, part 1): the trace `A1.rTr` is the base change of `A1.rTrK` (`rTr_bc`)
* `S4.Def_RP_EtCupA_Fc`: S4-EtCup-A, STALK: **the relative cup pairing at a rational point is the absolute cup pairing**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_BcIsoS =====
section

/-!
# S4-EtCup-A, STALK (K2, L4): `bcIsoBC` is the `bcS` of the base change square

* `CptSq.bcS_compId`: the generic comparison, with all squares, maps and isomorphisms ABSTRACT (`HEq` to `bcS`);
* `bcIsoBC_hom_eq : (bcIsoBC .. c hc n F).hom = ((CptSq.ofBC c g).bcS Λ n).app F`, its instance for `ofIt c g`,
  `ofIso (bcItIso c g)`, `ofBC c g`.

KERNEL RULE s14: prove the statement for variables (`q.gX = a` removed by `subst`, concrete morphisms as variables
with an `HEq` hypothesis) and only instantiate at the end; the unfolding of the concrete iso is one `rfl` at the
`Iso` level (`Iso.trans` is a regular definition: arguments first). 50 s of kernel time became 5 s.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC

section

end

namespace CptSq

variable {Λ : Type} [CommRing Λ] {X'' X' S' X S : Scheme.{0}} {f'' : X'' ⟶ S'} {f' : X' ⟶ S'}
  {f : X ⟶ S} {c'' : Cpt f''} {c' : Cpt f'} {c : Cpt f} {g : S' ⟶ S}

/-- **`bcS` of a base change square factored through an iterated square and an isomorphism over `S'`**, with all the
data abstract (KERNEL RULE s14: the concrete squares are only instantiated, never compared under `.app`). -/
theorem bcS_compId (q₁ : CptSq c' c g) (q₂ : CptSq c'' c' (𝟙 S')) (q : CptSq c'' c g)
    {a₁ : X' ⟶ X} {a₂ : X'' ⟶ X'} {a : X'' ⟶ X} (h₁ : q₁.gX = a₁) (h₂ : q₂.gX = a₂) (h : q.gX = a)
    (hX : a₂ ≫ a₁ = a) (hZ : q.gZ = q₂.gZ ≫ q₁.gZ) (hP : q.gP = q₂.gP ≫ q₁.gP) (n : ℕ) (F : EtSh Λ X)
    (M₁ : (pull g Λ).obj ((c.Rshriek Λ n).obj F) ≅ (c'.Rshriek Λ n).obj ((pull a₁ Λ).obj F))
    (hM : HEq M₁.hom ((q₁.bcS Λ n).app F))
    (T₂ : c'.Rshriek Λ n ⋙ pull (𝟙 S') Λ ≅ pull a₂ Λ ⋙ c''.Rshriek Λ n)
    (hT : HEq T₂.hom (q₂.bcS Λ n))
    (I : (pull g Λ).obj ((c.Rshriek Λ n).obj F) ≅ (c''.Rshriek Λ n).obj ((pull a Λ).obj F))
    (hI : I = M₁ ≪≫ ((pullIdIso Λ S').app _).symm ≪≫ T₂.app ((pull a₁ Λ).obj F) ≪≫
      (c''.Rshriek Λ n).mapIso (((pullCompIso Λ a₂ a₁).app F).symm ≪≫ (pullCongr Λ hX).app F)) :
    HEq I.hom ((q.bcS Λ n).app F) := by
  subst h₁ h₂ h hI
  have e₁ : M₁.hom = (q₁.bcS Λ n).app F := eq_of_heq hM
  have e₂ : T₂.hom = q₂.bcS Λ n := eq_of_heq hT
  have H := bcS_comp' (Λ := Λ) q₁ q₂ q (Category.id_comp g).symm hX.symm hZ hP n F
  rw [pullIdIso_left_inv] at H
  have hN := (pullIdIso Λ S').inv.naturality ((q₁.bcS Λ n).app F)
  apply heq_of_eq
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.trans_hom, e₁,
    Iso.symm_hom, Iso.app_inv, Iso.app_hom, e₂, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    ← NatTrans.comp_app, ← pciInv']
  refine compId_asm _ _ _ ((c''.Rshriek Λ n).mapIso ((pullCompIso' Λ q₂.gX q₁.gX q.gX hX.symm).app F)) _ ?_
  refine (congrArg (· ≫ (q₂.bcS Λ n).app ((pull q₁.gX Λ).obj F)) hN).trans ?_
  exact (Category.assoc _ _ _).trans H

end CptSq

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S' ⟶ S) [LocallyOfFiniteType (g ≫ gS)]

/-- **`bcIsoBC` is the `bcS` of the base change square `c.baseChange g ⟶ c`.** -/
theorem bcIsoBC_hom_eq {X : Scheme.{0}} {f : X ⟶ S} (c : Cpt f) (hc : IsTower K gS c.fbar) (n : ℕ)
    (F : EtSh Λ X) :
    (bcIsoBC K Λ p l hl m hΛ gS g c hc n F).hom = ((CptSq.ofBC c g).bcS Λ n).app F :=
  eq_of_heq (CptSq.bcS_compId (Λ := Λ) (CptSq.ofIt c g) (CptSq.ofIso (bcItIso c g)) (CptSq.ofBC c g)
    (a₁ := itgX c g) (a₂ := (bcItIso c g).eX.hom) (a := pullback.fst f g) rfl rfl rfl (bcItIso_eX_comp c g)
    (IsPullback.isoPullback_hom_fst (isPb_Zc c g)).symm (Category.id_comp _).symm n F
    (bcMorIso K Λ p l hl m hΛ gS g c hc n F) (bcMorIso_heq K Λ p l hl m hΛ gS g c hc n F)
    (cptTr (bcItIso c g) Λ n) (heq_of_eq (CptSq.ofIso_bcS_nat (bcItIso c g) n))
    (bcIsoBC K Λ p l hl m hΛ gS g c hc n F) rfl)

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

end ToBC

/-- **Pasting isomorphisms**: if `q = q₁ ∘ q₂` and the base change maps of `q₁`, `q₂` are isomorphisms, so is `q`'s. -/
theorem isIso_bcS_paste {Λ : Type} [CommRing Λ] {X'' X' S'' S' X S : Scheme.{0}} {f'' : X'' ⟶ S''} {f' : X' ⟶ S'}
    {f : X ⟶ S} {c'' : Cpt f''} {c' : Cpt f'} {c : Cpt f} {g : S' ⟶ S} {g' : S'' ⟶ S'} {h : S'' ⟶ S}
    (q₁ : CptSq c' c g) (q₂ : CptSq c'' c' g') (q : CptSq c'' c h) (hB : h = g' ≫ g) (hX : q.gX = q₂.gX ≫ q₁.gX)
    (hZ : q.gZ = q₂.gZ ≫ q₁.gZ) (hP : q.gP = q₂.gP ≫ q₁.gP) (n : ℕ) (F : EtSh Λ X)
    (h1 : IsIso ((q₁.bcS Λ n).app F)) (h2 : IsIso ((q₂.bcS Λ n).app ((pull q₁.gX Λ).obj F))) :
    IsIso ((q.bcS Λ n).app F) :=
  isoPaste_alg (c''.Rshriek Λ n) ((pullCompIso' Λ g' g h hB).app ((c.Rshriek Λ n).obj F)) _ _
    ((q.bcS Λ n).app F) ((pullCompIso' Λ q₂.gX q₁.gX q.gX hX).app F)
    (CptSq.bcS_comp' q₁ q₂ q hB hX hZ hP n F) (Functor.map_isIso _ _) h2

section Free

end Free

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S' ⟶ S) [LocallyOfFiniteType (g ≫ gS)]

include p hl hΛ gS in
theorem isIso_bcS_ofBC {X : Scheme.{0}} {f : X ⟶ S} (c : Cpt f) (hc : IsTower K gS c.fbar) (n : ℕ) (F : EtSh Λ X) :
    IsIso (((CptSq.ofBC c g).bcS Λ n).app F) := by
  rw [← bcIsoBC_hom_eq K Λ p l hl m hΛ gS g c hc n F]
  infer_instance

include p hl hΛ gS in
/-- **Base change along a square with cartesian ambient scheme is an isomorphism.** -/
theorem isIso_bcS_of_pb {X X' : Scheme.{0}} {f : X ⟶ S} {f' : X' ⟶ S'} {c : Cpt f} {c' : Cpt f'}
    (hc : IsTower K gS c.fbar) (q : CptSq c' c g) (hP : IsPullback q.gP c'.fbar c.fbar g) (n : ℕ) (F : EtSh Λ X) :
    IsIso ((q.bcS Λ n).app F) :=
  isIso_bcS_paste (CptSq.ofBC c g) (toBC q) q (Category.id_comp g).symm (toBC_gX q).symm (toBC_gZ q).symm
    (toBC_gP q).symm n F (isIso_bcS_ofBC K Λ p l hl m hΛ gS g c hc n F)
    (haveI := isIso_toBC_gP q hP
     isIso_bcS_of_isIso (toBC q) n _)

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPD2A

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS]

include p hl hΛ in
theorem isIso_bcS_ofBC_A1 (n : ℕ) (F : EtSh Λ (A1 K)) :
    IsIso (((CptSq.ofBC (A1.cpt K) gS).bcS Λ n).app F) := by
  have : LocallyOfFiniteType (gS ≫ 𝟙 (Spec (CommRingCat.of K))) := by
    rw [Category.comp_id]
    infer_instance
  rw [← bcIsoBC_hom_eq K Λ p l hl m hΛ (𝟙 _) gS (A1.cpt K) (C2.isTower_A1 K) n F]
  infer_instance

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

section Gen

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (gS' : S' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS']
  {X : Scheme.{0}} {f : X ⟶ S} [IsNoetherian X] [LocallyOfFiniteType (f ≫ gS)]
  {X' : Scheme.{0}} {f' : X' ⟶ S'} [IsNoetherian X'] [LocallyOfFiniteType (f' ≫ gS')]
  {c : Cpt f} {c' : Cpt f'} {g : S' ⟶ S} (q : CptSq c' c g)

include p hl hΛ gS in
/-- The vanishing hypothesis passes to a cartesian base change. -/
theorem isZero_bc [LocallyOfFiniteType (g ≫ gS)] (hc : C2.IsTower K gS c.fbar)
    (hP : IsPullback q.gP c'.fbar c.fbar g) (n : ℕ) (F : EtSh Λ X) (hF : IsZero ((c.Rshriek Λ n).obj F)) :
    IsZero ((c'.Rshriek Λ n).obj ((pull q.gX Λ).obj F)) := by
  have := isIso_bcS_of_pb K Λ p l hl m hΛ gS g hc q hP n F
  exact (Functor.map_isZero (pull g Λ) hF).of_iso (asIso ((q.bcS Λ n).app F)).symm

include p hl hΛ gS in
/-- The freeness hypothesis passes to a cartesian base change. -/
theorem free_bc [LocallyOfFiniteType (g ≫ gS)] (hc : C2.IsTower K gS c.fbar)
    (hP : IsPullback q.gP c'.fbar c.fbar g) (n : ℕ) (F : EtSh Λ X) (hF : FreeClosedStalks Λ ((c.Rshriek Λ n).obj F)) :
    FreeClosedStalks Λ ((c'.Rshriek Λ n).obj ((pull q.gX Λ).obj F)) := by
  have := isIso_bcS_of_pb K Λ p l hl m hΛ gS g hc q hP n F
  exact freeClosedStalks_of_iso (asIso ((q.bcS Λ n).app F)) (freeClosedStalks_pull gS g hF)

end Gen

section Fib

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) {U : Scheme.{0}}
  (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι] (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _)
  (k : A1 K ⟶ U) (hk : secL gS σ hσ (A1.toSpecK K) = k ≫ ι)

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS] [IsNoetherian U]
  [LocallyOfFiniteType ((ι ≫ pullback.snd (A1.toSpecK K) gS) ≫ gS)]

include p hl hΛ in
/-- **The base change maps of the fibre at a rational point are isomorphisms.** -/
theorem isIso_bcS_stSq (n : ℕ) (F : EtSh Λ U) : IsIso (((stSq K gS ι σ hσ k hk).bcS Λ n).app F) := by
  have : LocallyOfFiniteType (σ ≫ gS) := by rw [hσ]; infer_instance
  exact isIso_bcS_of_pb K Λ p l hl m hΛ gS σ (hcU K gS ι) _ (isPb_stSq K gS ι σ hσ k hk) n F

include p hl hΛ hσ hk in
theorem isZero_stSq (n : ℕ) (F : EtSh Λ U) (hF : IsZero (((cU K gS ι).Rshriek Λ n).obj F)) :
    IsZero (((A1.cpt K).Rshriek Λ n).obj ((pull k Λ).obj F)) := by
  have : LocallyOfFiniteType (σ ≫ gS) := by rw [hσ]; infer_instance
  exact isZero_bc K Λ p l hl m hΛ gS (stSq K gS ι σ hσ k hk) (hcU K gS ι) (isPb_stSq K gS ι σ hσ k hk) n F hF

end Fib

end RamanujanPetersson.EtCupA

end

end


