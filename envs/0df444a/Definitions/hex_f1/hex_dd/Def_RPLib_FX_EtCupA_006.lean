-- Prove2me | Definitions.hex_f1.hex_dd.Def_RPLib_FX_EtCupA_006
-- name    : RPLib_FX_EtCupA_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:29:30.758732+00:00
-- url     : https://prove2.me/theorems/f1dd33f7-4186-58e3-af5b-3e66c9db69cc
-- title:
--   The relative cup pairing of an open curve over a base, library file 006
-- statement:
--   File 006 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
--   * `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--   * `S4.Def_RP_EtCupA_BcIsoS`: S4-EtCup-A, STALK (K2, L4): `bcIsoBC` is the `bcS` of the base change square
--   * `S4.Def_RP_EtCupA_DC`: S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal
--   * `S4.Def_RP_EtCupA_Abs`: S4-EtCup-A, part 5: the absolute cup pairing on `A^1_K` (the same recipe over `Spec K`)
--   * `S4.Def_RP_EtCupA_Tf`: S4-EtCup-A, STALK (T): the trace of `A^1 × S ⟶ S` at a rational point
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_3e.hex_a5.Def_RPLib_FX_EtArithA_001
import Definitions.hex_3b.hex_e1.Def_RPLib_FX_EtPBCC3_035

/-!
# The relative cup pairing of an open curve over a base, library file 006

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

* `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
* `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
* `S4.Def_RP_EtCupA_BcIsoS`: S4-EtCup-A, STALK (K2, L4): `bcIsoBC` is the `bcS` of the base change square
* `S4.Def_RP_EtCupA_DC`: S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal
* `S4.Def_RP_EtCupA_Abs`: S4-EtCup-A, part 5: the absolute cup pairing on `A^1_K` (the same recipe over `Spec K`)
* `S4.Def_RP_EtCupA_Tf`: S4-EtCup-A, STALK (T): the trace of `A^1 × S ⟶ S` at a rational point
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_LisseDual =====
section

/-!
# S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual

`IsLisseProj Λ F`: `F` is locally constant with finite projective values (over a local ring such as
`Λ = O/λ^n` these are the lisse sheaves with free values). The class is stable under `f^*`, `⊗`,
`Hom` and the dual (`IsLisseProj.pull/tens/hom/dual`), and the stalk of `F^∨` at every geometric
point is the dual of the stalk of `F` (`IsLisseProj.stalk_dual`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

variable (Λ) in
/-- `F` is lisse with finite projective local values. -/
def IsLisseProj (F : EtSh Λ X) : Prop :=
  ∀ x : X, ∃ (U : X.Etale) (v : U.left), U.hom v = x ∧
    ∃ M : ModuleCat.{u} Λ, Module.Finite Λ M ∧ Module.Projective Λ M ∧
      Nonempty ((pull U.hom Λ).obj F ≅ constSh Λ U.left M)

theorem IsLisseProj.isLisse {F : EtSh Λ X} (hF : IsLisseProj Λ F) : IsLisse Λ F := fun x => by
  obtain ⟨U, v, hv, M, hM, -, e⟩ := hF x
  exact ⟨U, v, hv, M, hM, e⟩

/-- **`f^*` preserves `IsLisseProj`.** -/
theorem IsLisseProj.pull {Y : Scheme.{u}} (f : X ⟶ Y) {F : EtSh Λ Y} (hF : IsLisseProj Λ F) :
    IsLisseProj Λ ((EtSheaves.pull f Λ).obj F) := by
  intro x
  obtain ⟨U, v, hv, M, hM, hP, ⟨e⟩⟩ := hF (f x)
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback v x hv
  exact ⟨(etPull f).obj U, z, hz, M, hM, hP, ⟨pullLocalIso f U M e⟩⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtArith_P_H0EvB =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`

* `evG_comp_mk₀`: `evG` after composing with `mk₀ φ` is the stalk map of `φ`;
* `ptHom_oneG`, `evG_ptHom`: a morphism of points carries `1` to `1` and `evG` to `evG`; **`evG_kPt`**: through
  `kPtStalkIso`, `h0Eval` at `ptCtr s` is `evG` at the `K`-point `s`;
* `pullUnit_oneG`: `pullUnit` and `SqMor.stalkTr` agree on `1`;
* **`evG_pull`**: the pull-back of a degree-`0` class, evaluated at `s₂`, is the stalk transport of its value at `s₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Ev

variable (Λ : Type u) [CommRing Λ]

theorem iso_inv_hom_apply {C : Type*} [Category C] {F G : C ⥤ ModuleCat.{u} Λ} (e : F ≅ G) (X : C)
    (y : F.obj X) : (e.inv.app X).hom ((e.hom.app X).hom y) = y := by
  change (e.hom.app X ≫ e.inv.app X).hom y = y
  rw [Iso.hom_inv_id_app]
  rfl

end Ev

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Sq =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)

* germ formulas: `pullStalkIso_inv_germ`, `trPt` (the fibre element a stalk transport attaches) and `stalkTr_germ`,
  `stalkF_map_germ`, `germ_map`, `sqN_pbSec1` (`sqN` on a double pull-back section);
* fibre elements: `liftOf_fMI_hom_fst`, `liftOf_ptMor`, `liftOf_trPt`, `fib2_ext` (over a double pull-back an element
  is determined by its `W`-component), `sqA_left`, `fibL`, `fibR`;
* **`stalkTr_sqQ`** (A1): for a square `h' ≫ ιY = ιX ≫ h` and geometric points `t₂ ⟶ t₁` (`σ`, `wX`), the stalk
  transport along `ιY` followed by `pullStalkIso h'` and the stalk of `sqQ` equals `pullStalkIso h` followed by the
  stalk transport along `ιX`.
Rule used throughout: terms like `ptMor s (s₂.map e) m.σ _` are ill-typed at `instances` transparency (`(s.map e).Ω`
is `s.Ω` only after unfolding `GeomPt.map`), so `rw`/`simp`/`erw` fail or time out on such goals; the proofs are
term-mode chains of instantiated lemmas.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Sq

variable {Λ : Type u} [CommRing Λ]

/-- `pullStalkIso.inv` on germs. -/
theorem pullStalkIso_inv_germ {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X) (G : EtSh Λ Y) (W : Y.Etale)
    (a : (s.map f).point.fiber.obj W) (z : G.obj.obj (op W)) :
    ((pullStalkIso f Λ s).inv.app G).hom (((s.map f).point.toPresheafFiber W a G.obj).hom z) =
      (s.point.toPresheafFiber ((etPull f).obj W) ((fiberMapIso f s).hom.app W a) ((pull f Λ).obj G).obj).hom
        (pbSec f z) := by
  have hP := pullStalkIso_germ (f := f) (s := s) (Λ := Λ) G W ((fiberMapIso f s).hom.app W a) z
  rw [fiberMapIso_inv_hom, unit_pbSec] at hP
  rw [← hP]
  exact iso_inv_hom_apply Λ (pullStalkIso f Λ s) G _

end Sq

end RamanujanPetersson.EtArithP

end

end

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
variable (Λ : Type) [CommRing Λ]

theorem pullIdIso_left_inv {W' W : Scheme.{0}} (e : W' ⟶ W) (M : EtSh Λ W) :
    (pullCompIso' Λ (𝟙 W') e e (Category.id_comp e).symm).hom.app M =
      (pullIdIso Λ W').inv.app ((pull e Λ).obj M) := by
  rw [← cancel_mono ((pullIdIso Λ W').hom.app ((pull e Λ).obj M)), pullIdIso_left, Iso.inv_hom_id_app]
  rfl

/-- `pciInv` at the nat level (generic, cheap kernel check). -/
theorem pciInv' {A A' C : Scheme.{0}} (p : A ⟶ A') (c : A' ⟶ C) (pc : A ⟶ C) (h : p ≫ c = pc) :
    (pullCompIso' Λ p c pc h.symm).inv = (pullCompIso Λ p c).inv ≫ (pullCongr Λ h).hom :=
  rfl

end

theorem compId_asm {C : Type*} [Category C] {A B D E G : C} (m : A ⟶ B) (i : B ⟶ D) (t : D ⟶ E) (e : G ≅ E)
    (x : A ⟶ G) (H : (m ≫ i) ≫ t = x ≫ e.hom) : m ≫ i ≫ t ≫ e.inv = x := by
  rw [← Category.assoc, ← Category.assoc, H, Category.assoc, Iso.hom_inv_id, Category.comp_id]

namespace CptSq

end CptSq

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

/-- Generic (all variables): absorb `pushCompIso ≫ pushCongr p` into `pushCompIso'`; the proof `p` is implicit, so
an instance copies the goal's proof term and the kernel compares syntactically equal terms. -/
theorem pci'_eq_gen {A B C : Scheme.{u}} {g : A ⟶ B} {f : B ⟶ C} {gf : A ⟶ C} {p : g ≫ f = gf}
    (e : gf = g ≫ f) (F : EtSh Λ A) {W : EtSh Λ C} (k : (push gf Λ).obj F ⟶ W) :
    (pushCompIso Λ g f).hom.app F ≫ (pushCongr (Λ := Λ) p).hom.app F ≫ k =
      (pushCompIso' Λ g f gf e).hom.app F ≫ k := by
  simp only [pushCompIso', Iso.trans_hom, NatTrans.comp_app, Category.assoc]

end Ext

section DC

end DC

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_Abs =====
section

/-!
# S4-EtCup-A, part 5: the absolute cup pairing on `A^1_K` (the same recipe over `Spec K`)

For `A1.cpt K` (the compactification `A^1_K ⊆ P^1_K` over `Spec K`, a tower by `C2.isTower_A1`):
* `trA : R^2 Γ_c(A^1_K, Λ) ⟶ Λ(-1)`: `R^2(Λ ≅ Λ(1))`, the absolute trace `C3.A1.rTrK` and `Λ ≅ Λ(-1)`;
* **`cupAbs M … : H^1_c(A^1_K, M) ⊗ H^1_c(A^1_K, M^∨) ⟶ Λ(-1)`** (sheaves on `Spec K`) `:= cupG` with `tr := trA`;
* `a4Abs`: its adjoint `H^1_c(A^1_K, M^∨) ⟶ Hom(H^1_c(A^1_K, M), Λ(-1))`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtPBC.C3

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **The absolute trace into `Λ(-1)`**: `R^2 (A^1_K ⟶ Spec K)_! Λ ⟶ Λ(-1)`. -/
def trA : ((A1.cpt K).Rshriek Λ 2).obj (unitSh Λ (A1 K)) ⟶ tw K Λ (l ^ m) (Spec (CommRingCat.of K)) (-1) :=
  ((A1.cpt K).Rshriek Λ 2).map (twTrivL K Λ l hl m hΛ (A1 K) 1).inv ≫ (A1.rTrK K Λ p l hl m hΛ).hom ≫
    (twTrivL K Λ l hl m hΛ (Spec (CommRingCat.of K)) (-1)).inv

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtPBC.EtMV

attribute [local instance 2000] Etale.instOfIsOpenImmersion

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι] (σ : Spec (CommRingCat.of K) ⟶ S) (hσ : σ ≫ gS = 𝟙 _) (k : A1 K ⟶ U)

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) [IsNoetherian S] [LocallyOfFiniteType gS]

theorem trA_eq : trA K Λ p l hl m hΛ = ((A1.cpt K).Rshriek Λ 2).map (twTrivL K Λ l hl m hΛ (A1 K) 1).inv ≫
    (A1.rTrK K Λ p l hl m hΛ).hom ≫ (twTrivL K Λ l hl m hΛ (Spec (CommRingCat.of K)) (-1)).inv := rfl

end RamanujanPetersson.EtCupA

end

end


