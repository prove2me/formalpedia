-- Prove2me | Definitions.hex_ca.hex_82.Def_RPLib_FX_EC1b_003
-- name    : RPLib_FX_EC1b_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:14:58.416068+00:00
-- url     : https://prove2.me/theorems/ca828af3-12d3-597a-baf5-b374dbced4e2
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 003
-- statement:
--   File 003 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_H0EvC`: S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtArith_C1b_StkPt`: S4-EtArith-C1b, (O1) sub-target S3, step 2: **stalk transport across morphisms of points**
--   * `S4.Def_RP_EtArith_C1b_ResSq`: S4-EtArith-C1b, (O1) sub-target S3, step 3: **stalk transport in `resTrIso` form**
--   * `S4.Def_RP_EtArith_C1b_SpTr`: S4-EtArith-C1b, (O1) spEta step: **twisted specialization in `stalkTr` form**
--   * `S4.Def_RP_EtArith_C1b_S4i`: S4-EtArith-C1b, (O1) sub-target S4b (instance): `c1gEinv S` through `genIso` is `eG`
--   * `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
--   * `S4.Def_RP_EtArith_C1b_S5a`: S4-EtArith-C1b, (S5) step (a): the two chart readings of one lift are conjugate under `trSep`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_f1.hex_dd.Def_RPLib_FX_EtCupA_006
import Definitions.hex_f3.hex_d2.Def_RPLib_FX_Lisse2D_029

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 003

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_H0EvC`: S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point
* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtArith_C1b_StkPt`: S4-EtArith-C1b, (O1) sub-target S3, step 2: **stalk transport across morphisms of points**
* `S4.Def_RP_EtArith_C1b_ResSq`: S4-EtArith-C1b, (O1) sub-target S3, step 3: **stalk transport in `resTrIso` form**
* `S4.Def_RP_EtArith_C1b_SpTr`: S4-EtArith-C1b, (O1) spEta step: **twisted specialization in `stalkTr` form**
* `S4.Def_RP_EtArith_C1b_S4i`: S4-EtArith-C1b, (O1) sub-target S4b (instance): `c1gEinv S` through `genIso` is `eG`
* `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
* `S4.Def_RP_EtArith_C1b_S5a`: S4-EtArith-C1b, (S5) step (a): the two chart readings of one lift are conjugate under `trSep`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_H0EvC =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point

* `ptSq e t₁ t₂ σ w`: the `(𝟙, 𝟙)`-square of geometric points over `e`;
* `evG_hiso`: `evG` after `Hiso e` is the stalk map of `e.hom`;
* **`evG_arithE`**: `arithE` on `H^0(P, c.ext G)`, evaluated at a geometric point, is the stalk transport along `d.eP`
  followed by the stalk maps of `extTrApp` and `c.ext φ`.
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

/-- The `(𝟙, 𝟙)`-square of geometric points over `e` (reducible: `(ptSq e ..).eS` is `e` at instance
transparency, so statements composing its `stalkTr` with maps at `e^*` stay well-typed for `rw`). -/
abbrev ptSq {S₁ S₂ : Scheme.{u}} (e : S₂ ⟶ S₁) (t₁ : GeomPt S₁) (t₂ : GeomPt S₂)
    (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) (w : t₂.pt ≫ e = σ ≫ t₁.pt) :
    SqMor (𝟙 S₁) (𝟙 S₂) t₁ t₂ where
  eP := e
  eS := e
  wE := by rw [Category.id_comp, Category.comp_id]
  σ := σ
  wσ := w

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

/-- The fibre element of `s₂` over `eS^* U` that the stalk transport attaches to `a` (well-typed wrapper). -/
def trPt {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁} {s₂ : GeomPt S₂}
    (m : SqMor g₁ g₂ s₁ s₂) {U : S₁.Etale} (a : s₁.point.fiber.obj U) : s₂.point.fiber.obj ((etPull m.eS).obj U) :=
  (fiberMapIso m.eS s₂).hom.app U ((ptMor s₁ (s₂.map m.eS) m.σ m.wσ.symm).hom.app U a)

/-- `SqMor.stalkTr` on germs. -/
theorem stalkTr_germ {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁}
    {s₂ : GeomPt S₂} (m : SqMor g₁ g₂ s₁ s₂) (G : EtSh Λ S₁) (U : S₁.Etale) (a : s₁.point.fiber.obj U)
    (z : G.obj.obj (op U)) :
    (m.stalkTr G).hom ((s₁.point.toPresheafFiber U a G.obj).hom z) =
      (s₂.point.toPresheafFiber ((etPull m.eS).obj U) (trPt m a) ((pull m.eS Λ).obj G).obj).hom (pbSec m.eS z) :=
  (congrArg (fun y => (isoInvN (pullStalkIso m.eS Λ s₂) G).hom y)
    (stalkMor_germ s₁ (s₂.map m.eS) m.σ m.wσ.symm Λ G U a z)).trans (pullStalkIso_inv_germ m.eS s₂ G U _ z)

theorem liftOf_fMI_hom_fst {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X) (W : Y.Etale)
    (b : (s.map f).point.fiber.obj W) :
    (s.liftOf ((fiberMapIso f s).hom.app W b)).left ≫ pullback.fst W.hom f = ((s.map f).liftOf b).left := by
  have e := left_fiberMapIso_inv f s W ((fiberMapIso f s).hom.app W b)
  rw [fiberMapIso_inv_hom] at e
  exact e.symm

theorem liftOf_trPt {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁}
    {s₂ : GeomPt S₂} (m : SqMor g₁ g₂ s₁ s₂) (U : S₁.Etale) (a : s₁.point.fiber.obj U) :
    (s₂.liftOf (trPt m a)).left ≫ pullback.fst U.hom m.eS = m.σ ≫ (s₁.liftOf a).left :=
  liftOf_fMI_hom_fst m.eS s₂ U _

theorem sqA_left {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) (W : Y.Etale) :
    ((etPullCompIso h' ιY).inv.app W ≫ etPullCongr w W ≫ (etPullCompIso ιX h).hom.app W).left ≫
        pullback.fst ((etPull h).obj W).hom ιX ≫ pullback.fst W.hom h =
      pullback.fst ((etPull ιY).obj W).hom h' ≫ pullback.fst W.hom ιY := by
  rw [etLeft_comp, etLeft_comp, Category.assoc, Category.assoc, etPullCompIso_hom_fst_fst, etPullCongr_left_fst,
    etPullCompIso_inv_fst]

theorem fibL {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) (t₂ : GeomPt Xs) (W : Y.Etale) (b : (t₂.map h').point.fiber.obj ((etPull ιY).obj W)) :
    (t₂.liftOf (t₂.point.fiber.map ((etPullCompIso h' ιY).inv.app W ≫ etPullCongr w W ≫
        (etPullCompIso ιX h).hom.app W) ((fiberMapIso h' t₂).hom.app _ b))).left ≫
        pullback.fst ((etPull h).obj W).hom ιX ≫ pullback.fst W.hom h =
      ((t₂.map h').liftOf b).left ≫ pullback.fst W.hom ιY :=
  ((congrArg (· ≫ pullback.fst ((etPull h).obj W).hom ιX ≫ pullback.fst W.hom h)
    (liftOf_map_left' t₂ _ ((fiberMapIso h' t₂).hom.app _ b))).trans (Category.assoc _ _ _)).trans
    ((congrArg (_ ≫ ·) (sqA_left ιX ιY h h' w W)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.fst W.hom ιY) (liftOf_fMI_hom_fst h' t₂ _ b))))

/-- `σ` retyped between the mapped points (`(t.map h).Ω` is `t.Ω` only after unfolding `GeomPt.map`); statements
use it so that they stay well-typed at instance transparency. -/
def mapσ {X Y Xs Ys : Scheme.{u}} (h : X ⟶ Y) (h' : Xs ⟶ Ys) {t₁ : GeomPt X} {t₂ : GeomPt Xs}
    (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) :
    Spec (CommRingCat.of (t₂.map h').Ω) ⟶ Spec (CommRingCat.of (t₁.map h).Ω) :=
  σ

theorem sqPt_w {X Y Xs Ys : Scheme.{u}} {ιX : Xs ⟶ X} {ιY : Ys ⟶ Y} {h : X ⟶ Y} {h' : Xs ⟶ Ys}
    (w : h' ≫ ιY = ιX ≫ h) {t₁ : GeomPt X} {t₂ : GeomPt Xs}
    {σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)} (wX : t₂.pt ≫ ιX = σ ≫ t₁.pt) :
    (t₂.map h').pt ≫ ιY = mapσ h h' σ ≫ (t₁.map h).pt := by
  change (t₂.pt ≫ h') ≫ ιY = σ ≫ t₁.pt ≫ h
  rw [Category.assoc, w, ← Category.assoc, wX, Category.assoc]

theorem fibR {X Y Xs : Scheme.{u}} (ιX : Xs ⟶ X) (h : X ⟶ Y) (t₁ : GeomPt X) (t₂ : GeomPt Xs)
    (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) (wX : t₂.pt ≫ ιX = σ ≫ t₁.pt) (W : Y.Etale)
    (a : (t₁.map h).point.fiber.obj W) :
    (t₂.liftOf (trPt (ptSq ιX t₁ t₂ σ wX) ((fiberMapIso h t₁).hom.app W a))).left ≫
        pullback.fst ((etPull h).obj W).hom ιX ≫ pullback.fst W.hom h = σ ≫ ((t₁.map h).liftOf a).left :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst W.hom h)
    (liftOf_trPt (ptSq ιX t₁ t₂ σ wX) ((etPull h).obj W) ((fiberMapIso h t₁).hom.app W a)))).trans
    ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·) (liftOf_fMI_hom_fst h t₁ W a)))

end Sq

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B1_SpTwA =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres

For `τA : A ≃+* A` with Frobenius lift `s̃` (FibSig's `sLift`) and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}` (so `σ(t̄₂) = t̄₁ ∘ Spec θ`, `σ = Spec τA`):
* `tauS`: the transport of `s̃⁻¹` to `Ω_genS` (`tauS_alg`: `τA⁻¹`-semilinear);
* `spEta_left`: the lift of a specialized fibre point is `Spec(sepE⁻¹) ≫ genL`;
* **`fib_tw`**: there is `g ∈ Gal(η)` with `sp_{t₂}(σ^*(θ ≫ a)) = σ^*(s̃ ≫ g ≫ sp_{t₁} a)` for every fibre point `a`
  of every étale `W` (the fibre form of `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

section Tau

end Tau

section Conj

end Conj

section Pts

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- **The lift of a specialized fibre point**: `Spec(sepE⁻¹) ≫ genL_t(W, a)`. -/
theorem spEta_left (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
    [IsAlgClosed (Om t)] (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    ((geomPtAt (genPt A)).liftOf ((spEta k A t ht).hom.app W a)).left =
      Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
        SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) ≫
        genL t (PP A t) (chi_surjective k A t ht) (PP_ker A t) W a := by
  rw [← eS_inv_left, ← spNat_left t (genS A) (PP A t) (chi_surjective k A t ht) (PP_ker A t) (genS_pt A) W a]
  rfl

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C1b_StkPt =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S3, step 2: **stalk transport across morphisms of points**

For two `(g, s)`-squares `m : SqMor g₁ g₂ t₁ t₂` and `m' : SqMor g₁ g₂ s₁ s₂` with the same `eS` and morphisms of
points `f₁ : s₁ ⟶ t₁`, `f₂ : s₂ ⟶ t₂` compatible with the transported fiber points (`hpt`):
  `m.stalkTr G ≫ f₂^* = f₁^* ≫ m'.stalkTr G`   (`f^* = Hom.sheafFiber`).
Used with `f = ptIso (eO c t)` to move `c1g_stalkTr_chart1` (stalks at `t̄.map c`) to `resTrIso` (stalks at `c t`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

universe u

section StkPt

variable {Λ : Type u} [CommRing Λ]

/-- Germs under `Hom.sheafFiber f` of a morphism of points. -/
theorem c1g_sheafFiber_germ {Z : Scheme.{u}} {Φ₁ Φ₂ : (Z.smallEtaleTopology).Point} (f : Φ₁ ⟶ Φ₂)
    (F : EtSh Λ Z) (V : Z.Etale) (b : Φ₂.fiber.obj V) (y : F.obj.obj (op V)) :
    ((GrothendieckTopology.Point.Hom.sheafFiber f).app F).hom ((Φ₂.toPresheafFiber V b F.obj).hom y) =
      (Φ₁.toPresheafFiber V (f.hom.app V b) F.obj).hom y := by
  change (Φ₂.toPresheafFiber V b F.obj ≫ (GrothendieckTopology.Point.Hom.presheafFiber f).app F.obj).hom y = _
  simp [GrothendieckTopology.Point.Hom.presheafFiber]

variable {S₁ S₂ : Scheme.{u}} (e : S₂ ⟶ S₁) {s₁ t₁ : GeomPt S₁} {s₂ t₂ : GeomPt S₂}

/-- **Stalk transport commutes with morphisms of points** (elementwise). -/
theorem c1g_stalkTr_ptHom (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) (w : t₂.pt ≫ e = σ ≫ t₁.pt)
    (σ' : Spec (CommRingCat.of s₂.Ω) ⟶ Spec (CommRingCat.of s₁.Ω)) (w' : s₂.pt ≫ e = σ' ≫ s₁.pt)
    (f₁ : s₁.point ⟶ t₁.point) (f₂ : s₂.point ⟶ t₂.point)
    (hpt : ∀ (U : S₁.Etale) (a : t₁.point.fiber.obj U),
      f₂.hom.app ((etPull e).obj U) (EtArithP.trPt (ptSq e t₁ t₂ σ w) a) =
        EtArithP.trPt (ptSq e s₁ s₂ σ' w') (f₁.hom.app U a))
    (G : EtSh Λ S₁) (x : (t₁.stalkF Λ).obj G) :
    ((GrothendieckTopology.Point.Hom.sheafFiber f₂).app ((pull e Λ).obj G)).hom
        (((ptSq e t₁ t₂ σ w).stalkTr G).hom x) =
      ((ptSq e s₁ s₂ σ' w').stalkTr G).hom (((GrothendieckTopology.Point.Hom.sheafFiber f₁).app G).hom x) := by
  obtain ⟨j, z, rfl⟩ := EtPBC.C1.exists_germ t₁ G.obj x
  rw [EtArithP.stalkTr_germ (ptSq e t₁ t₂ σ w) G j.1 j.2 z, c1g_sheafFiber_germ, c1g_sheafFiber_germ,
    EtArithP.stalkTr_germ (ptSq e s₁ s₂ σ' w') G j.1 _ z, hpt]
-- real mathematics assumed here: none

end StkPt

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_ResSq =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S3, step 3: **stalk transport in `resTrIso` form**

For an open immersion `c : A ⟶ P`, automorphism-squares `c ≫ eP = eA ≫ c`, a point `y : A` and a lift `ℓ` of `eA`
at `ȳ`, the lift `σO := eO⁻¹ ≫ ℓ ≫ eO` of `eP` at `c y` (`c1gSigO`) satisfies: stalk transport along `σO` on `P`,
read through `resTrIso c y` and `pullIsoRes`, is the stalk transport along `ℓ` on `A` followed by `Mate.sqQ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

universe u

section ResSq

variable {A P : Scheme.{u}} (c : A ⟶ P) [IsOpenImmersion c] (y : A)

/-- The lift of `eP` at `c y` conjugate to the lift `ℓ` at `ȳ` under `eO c y`. -/
def c1gSigO (ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω)) :
    Spec (CommRingCat.of (geomPtAt (c y)).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (c y)).Ω) :=
  (EtCompact.GalTr.eO c y).inv.left ≫ ℓ ≫ (EtCompact.GalTr.eO c y).hom.left

variable {eP : P ⟶ P} {eA : A ⟶ A}
  {ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω)}

theorem c1gSigO_w (hc : c ≫ eP = eA ≫ c) (wX : (geomPtAt y).pt ≫ eA = ℓ ≫ (geomPtAt y).pt) :
    (geomPtAt (c y)).pt ≫ eP = c1gSigO c y ℓ ≫ (geomPtAt (c y)).pt := by
  have key : ∀ (eh : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (c y)).Ω))
      (ei : Spec (CommRingCat.of (geomPtAt (c y)).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω)),
      eh ≫ (geomPtAt (c y)).pt = (geomPtAt y).pt ≫ c → ei ≫ ((geomPtAt y).pt ≫ c) = (geomPtAt (c y)).pt →
      (geomPtAt (c y)).pt ≫ eP = (ei ≫ ℓ ≫ eh) ≫ (geomPtAt (c y)).pt := by
    intro eh ei h1 h2
    have h3 : (geomPtAt y).pt ≫ c ≫ eP = ℓ ≫ eh ≫ (geomPtAt (c y)).pt := by
      rw [hc, ← Category.assoc, wX, Category.assoc, h1]
    calc (geomPtAt (c y)).pt ≫ eP = (ei ≫ ((geomPtAt y).pt ≫ c)) ≫ eP := by rw [h2]
      _ = ei ≫ ((geomPtAt y).pt ≫ c ≫ eP) := by simp only [Category.assoc]
      _ = ei ≫ (ℓ ≫ eh ≫ (geomPtAt (c y)).pt) := by rw [h3]
      _ = _ := by simp only [Category.assoc]
  exact key _ _ (CategoryTheory.Over.w (EtCompact.GalTr.eO c y).hom)
    (CategoryTheory.Over.w (EtCompact.GalTr.eO c y).inv)

/-- `trPt` of a `ptSq` as an adjunction transpose. -/
theorem c1g_trPt_ptSq {S₁ S₂ : Scheme.{u}} (e : S₂ ⟶ S₁) (t₁ : GeomPt S₁) (t₂ : GeomPt S₂)
    (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) (w : t₂.pt ≫ e = σ ≫ t₁.pt)
    (U : S₁.Etale) (a : t₁.point.fiber.obj U) :
    EtArithP.trPt (ptSq e t₁ t₂ σ w) a =
      ((CategoryTheory.Over.mapPullbackAdj e).homEquiv (CategoryTheory.Over.mk t₂.pt)
        ((Scheme.Etale.forget S₁).obj U) (CategoryTheory.Over.homMk (U := (CategoryTheory.Over.map e).obj (CategoryTheory.Over.mk t₂.pt))
          (V := CategoryTheory.Over.mk t₁.pt) σ w.symm ≫ a) :
          t₂.point.fiber.obj ((etPull e).obj U)) := rfl

/-- The fiber map of `(ptIso e).inv` is precomposition with `e.inv`. -/
theorem c1g_ptIso_inv_app {X : Scheme.{u}} {s t : GeomPt X}
    (e : CategoryTheory.Over.mk s.pt ≅ CategoryTheory.Over.mk t.pt) (U : X.Etale) (b : s.point.fiber.obj U) :
    (EtCompact.GPtIso.ptIso e).inv.hom.app U b = (e.inv ≫ b : t.point.fiber.obj U) := rfl

theorem c1g_trPt_eO (hc : c ≫ eP = eA ≫ c) (wX : (geomPtAt y).pt ≫ eA = ℓ ≫ (geomPtAt y).pt)
    (U : P.Etale) (a : ((geomPtAt y).map c).point.fiber.obj U) :
    (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y)).inv.hom.app ((etPull eP).obj U)
        (EtArithP.trPt (ptSq eP ((geomPtAt y).map c) ((geomPtAt y).map c) (mapσ c c ℓ) (sqPt_w hc wX)) a) =
      EtArithP.trPt (ptSq eP (geomPtAt (c y)) (geomPtAt (c y)) (c1gSigO c y ℓ) (c1gSigO_w c y hc wX))
        ((EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y)).inv.hom.app U a) := by
  rw [c1g_trPt_ptSq, c1g_trPt_ptSq, c1g_ptIso_inv_app]
  refine (c1g_ptIso_inv_app _ _ _).trans ?_
  refine ((CategoryTheory.Over.mapPullbackAdj eP).homEquiv_naturality_left _ _).symm.trans ?_
  congr 1
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
  congr 1
  ext
  simp only [c1gSigO, mapσ, CategoryTheory.Over.map_map_left, CategoryTheory.Over.comp_left,
    CategoryTheory.Over.homMk_left, Category.assoc]
  have hl : (EtCompact.GalTr.eO c y).hom.left ≫ (EtCompact.GalTr.eO c y).inv.left = 𝟙 _ := by
    rw [← CategoryTheory.Over.comp_left, Iso.hom_inv_id, CategoryTheory.Over.id_left]
  congr 1
  have key : ∀ (eh : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (c y)).Ω))
      (ei : Spec (CommRingCat.of (geomPtAt (c y)).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω)),
      eh ≫ ei = 𝟙 _ → (ℓ ≫ eh) ≫ ei = ℓ := fun eh ei h => by rw [Category.assoc, h, Category.comp_id]
  exact (key _ _ hl).symm

variable (Λ : Type u) [CommRing Λ]

/-- Stalk transport along `ℓ` (pushed to `P`) against the one along `c1gSigO`, through the point iso `eO`. -/
theorem c1g_stalkTr_eO (hc : c ≫ eP = eA ≫ c) (wX : (geomPtAt y).pt ≫ eA = ℓ ≫ (geomPtAt y).pt)
    (Q : EtSh Λ P) (x : (((geomPtAt y).map c).stalkF Λ).obj Q) :
    ((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).inv.app ((pull eP Λ).obj Q)).hom
        (((ptSq eP ((geomPtAt y).map c) ((geomPtAt y).map c) (mapσ c c ℓ) (sqPt_w hc wX)).stalkTr Q).hom x) =
      ((ptSq eP (geomPtAt (c y)) (geomPtAt (c y)) (c1gSigO c y ℓ) (c1gSigO_w c y hc wX)).stalkTr Q).hom
        (((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).inv.app Q).hom x) :=
  c1g_stalkTr_ptHom eP _ _ _ _ _ _ (c1g_trPt_eO c y hc wX) Q x

-- real mathematics assumed here: none

end ResSq

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_SpTr =====
section

/-!
# S4-EtArith-C1b, (O1) spEta step: **twisted specialization in `stalkTr` form**

For a closed point `t` of `Spec A`, any lift `ℓ` of `σ = specAut τA` at `t̄` (`wX`), and any `S` with
`S ∘ ι = ι ∘ τA`: one `g ∈ Gal(η)` with `sp_t (tr_ℓ x) = c1gEinv S (g · sp_t x)` for every sheaf `G` and
`x ∈ G_{t̄}` (`c1g_sp_tr`, from `c1g_sp_pull_twS` with `θ := Spec.preimage ℓ`, `c1g_theta_of_lift`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

section SpTr

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [IsIntegrallyClosed A] (τA : A ≃+* A) (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A)) (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A)))) (Λ : Type) [CommRing Λ]

omit [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [IsIntegrallyClosed A] in
theorem c1g_stalkTr_eq (σ : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A))
    (ℓ : Spec (CommRingCat.of (geomPtAt t).Ω) ⟶ Spec (CommRingCat.of (geomPtAt t).Ω))
    (wX : (geomPtAt t).pt ≫ σ = ℓ ≫ (geomPtAt t).pt) (G : EtSh Λ (Spec (CommRingCat.of A))) :
    (ptSq σ (geomPtAt t) (geomPtAt t) ℓ wX).stalkTr G =
      (EtPBC.C1.stalkMor (geomPtAt t) ((geomPtAt t).map σ) ℓ wX.symm Λ).app G ≫
        (pullStalkIso σ Λ (geomPtAt t)).inv.app G := rfl

end SpTr

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_S4i =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S4b (instance): `c1gEinv S` through `genIso` is `eG`

`c1g_lift_of_sigO`, `c1g_lift_at`, `c1g_sig_at`: lifts through the point isomorphisms `eO`.
`c1g_s4b`: for the generic point `η` of `U'` there is `S` over `τ0` such that `eG ∘ genIso_{eY^* G} ∘ Ψ ∘ c1gEinv S`
is `genIso_G` after the `pullIsoRes` reading.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1

universe u

section S4i

/-- Conjugating an isomorphism by mutually inverse maps gives an isomorphism. -/
theorem c1g_isIso_conj {X Y : Scheme.{u}} (eh : X ⟶ Y) (ei : Y ⟶ X) (h1 : eh ≫ ei = 𝟙 X) (h2 : ei ≫ eh = 𝟙 Y)
    (σ : Y ⟶ Y) (hσ : IsIso σ) : IsIso (eh ≫ σ ≫ ei) := by
  haveI := hσ
  refine ⟨⟨eh ≫ inv σ ≫ ei, ?_, ?_⟩⟩
  · simp only [Category.assoc]
    rw [reassoc_of% h2, IsIso.hom_inv_id_assoc, h1]
  · simp only [Category.assoc]
    rw [reassoc_of% h2, IsIso.inv_hom_id_assoc, h1]

/-- A lift `σ'` of `eP` at `c y` is `c1gSigO c y ℓ` for a lift `ℓ` of `eA` at `ȳ`. -/
theorem c1g_lift_of_sigO {A' P' : Scheme.{u}} (c : A' ⟶ P') [IsOpenImmersion c] (y : A')
    {eP : P' ⟶ P'} {eA : A' ⟶ A'} (hc : c ≫ eP = eA ≫ c)
    (σ' : Spec (CommRingCat.of (geomPtAt (c y)).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (c y)).Ω))
    (hσ' : (geomPtAt (c y)).pt ≫ eP = σ' ≫ (geomPtAt (c y)).pt) :
    ∃ ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω),
      (geomPtAt y).pt ≫ eA = ℓ ≫ (geomPtAt y).pt ∧ c1gSigO c y ℓ = σ' ∧ (IsIso σ' → IsIso ℓ) := by
  have key : ∀ (eh : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (c y)).Ω))
      (ei : Spec (CommRingCat.of (geomPtAt (c y)).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω)),
      eh ≫ (geomPtAt (c y)).pt = (geomPtAt y).pt ≫ c → ei ≫ ((geomPtAt y).pt ≫ c) = (geomPtAt (c y)).pt →
      ei ≫ eh = 𝟙 _ →
      (geomPtAt y).pt ≫ eA = (eh ≫ σ' ≫ ei) ≫ (geomPtAt y).pt ∧ ei ≫ (eh ≫ σ' ≫ ei) ≫ eh = σ' := by
    intro eh ei h1 h2 h3
    have h3' : ∀ {Z : Scheme.{u}} (f : Spec (CommRingCat.of (geomPtAt (c y)).Ω) ⟶ Z), ei ≫ eh ≫ f = f := by
      intro Z f
      rw [← Category.assoc, h3, Category.id_comp]
    refine ⟨(cancel_mono c).1 ?_, ?_⟩
    · calc ((geomPtAt y).pt ≫ eA) ≫ c = ((geomPtAt y).pt ≫ c) ≫ eP := by
            rw [Category.assoc, Category.assoc, hc]
        _ = eh ≫ σ' ≫ (geomPtAt (c y)).pt := by rw [← h1, Category.assoc, hσ']
        _ = eh ≫ σ' ≫ ei ≫ ((geomPtAt y).pt ≫ c) := by rw [h2]
        _ = ((eh ≫ σ' ≫ ei) ≫ (geomPtAt y).pt) ≫ c := by simp only [Category.assoc]
    · simp only [Category.assoc]
      rw [h3', h3, Category.comp_id]
  have hl : (EtCompact.GalTr.eO c y).inv.left ≫ (EtCompact.GalTr.eO c y).hom.left = 𝟙 _ := by
    rw [← CategoryTheory.Over.comp_left, Iso.inv_hom_id, CategoryTheory.Over.id_left]
  have K := key _ _ (CategoryTheory.Over.w (EtCompact.GalTr.eO c y).hom)
    (CategoryTheory.Over.w (EtCompact.GalTr.eO c y).inv) hl
  have hl2 : (EtCompact.GalTr.eO c y).hom.left ≫ (EtCompact.GalTr.eO c y).inv.left = 𝟙 _ := by
    rw [← CategoryTheory.Over.comp_left, Iso.hom_inv_id, CategoryTheory.Over.id_left]
  exact ⟨(EtCompact.GalTr.eO c y).hom.left ≫ σ' ≫ (EtCompact.GalTr.eO c y).inv.left, K.1, K.2,
    fun hσ => c1g_isIso_conj _ _ hl2 hl σ' hσ⟩

/-- `c1g_lift_of_sigO` at a point `x = c y`, up to `HEq`. -/
theorem c1g_lift_at {A' P' : Scheme.{u}} (c : A' ⟶ P') [IsOpenImmersion c] (y : A')
    {eP : P' ⟶ P'} {eA : A' ⟶ A'} (hc : c ≫ eP = eA ≫ c) {x : P'} (h : c y = x)
    (σ' : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ Spec (CommRingCat.of (geomPtAt x).Ω))
    (hσ' : (geomPtAt x).pt ≫ eP = σ' ≫ (geomPtAt x).pt) (hI : IsIso σ') :
    ∃ (ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω))
      (_ : (geomPtAt y).pt ≫ eA = ℓ ≫ (geomPtAt y).pt), HEq σ' (c1gSigO c y ℓ) ∧ IsIso ℓ := by
  subst h
  obtain ⟨ℓ, wX, e, hI'⟩ := c1g_lift_of_sigO c y hc σ' hσ'
  exact ⟨ℓ, wX, heq_of_eq e.symm, hI' hI⟩

/-- The lift `c1gSigO c y ℓ` moved to a point `x = c y`, up to `HEq`. -/
theorem c1g_sig_at {A' P' : Scheme.{u}} (c : A' ⟶ P') [IsOpenImmersion c] (y : A')
    {eP : P' ⟶ P'} {eA : A' ⟶ A'} (hc : c ≫ eP = eA ≫ c) {x : P'} (h : c y = x)
    {ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω)}
    (wX : (geomPtAt y).pt ≫ eA = ℓ ≫ (geomPtAt y).pt) (hI : IsIso ℓ) :
    ∃ (σ : Spec (CommRingCat.of (geomPtAt x).Ω) ⟶ Spec (CommRingCat.of (geomPtAt x).Ω))
      (_ : (geomPtAt x).pt ≫ eP = σ ≫ (geomPtAt x).pt), HEq σ (c1gSigO c y ℓ) ∧ IsIso σ := by
  subst h
  refine ⟨c1gSigO c y ℓ, c1gSigO_w c y hc wX, HEq.rfl, ?_⟩
  have hl : (EtCompact.GalTr.eO c y).inv.left ≫ (EtCompact.GalTr.eO c y).hom.left = 𝟙 _ := by
    rw [← CategoryTheory.Over.comp_left, Iso.inv_hom_id, CategoryTheory.Over.id_left]
  have hl2 : (EtCompact.GalTr.eO c y).hom.left ≫ (EtCompact.GalTr.eO c y).inv.left = 𝟙 _ := by
    rw [← CategoryTheory.Over.comp_left, Iso.hom_inv_id, CategoryTheory.Over.id_left]
  exact c1g_isIso_conj _ _ hl hl2 ℓ hI

end S4i

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1_RelEMap =====
section

/-!
# S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions

* `relPair_map`, `relClass_map` (algebra): an equivariant map `ψ : E → E'` with `ψ ∘ i = i'` carries the
  relative pair of `(w, w')` to that of `(ψ w, ψ ∘ w')`;
* `RHom E E'`: a morphism of `RExt`s (`θ₁, θ₂` commuting with `f, g` and the identifications on `U`);
* **`RExt.relEOf_map`**: `E'.relEOf (θ₂ ∘ ε) = E.relEOf ε`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat

section Alg

variable {Λ : Type} [CommRing Λ] {P : Type} [Group P] [TopologicalSpace P] {S : Type}
  {M : Type} [AddCommGroup M] [Module Λ M] {E E' : Type} [AddCommGroup E] [Module Λ E]
  [AddCommGroup E'] [Module Λ E'] {ρ : Representation Λ P M} {ρE : Representation Λ P E}
  {ρE' : Representation Λ P E'} {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ} {i' : M →ₗ[Λ] E'} {p' : E' →ₗ[Λ] Λ}

/-- **The relative pair is natural** in maps of extensions inducing the identity on `M`. -/
theorem relPair_map (h : IsRepExt ρ ρE i p) (h' : IsRepExt ρ ρE' i' p') (ψ : E →ₗ[Λ] E')
    (hψi : ∀ m, ψ (i m) = i' m) (hψρ : ∀ g v, ψ (ρE g v) = ρE' g (ψ v)) (w : E) (w' : S → E)
    (hp : ∀ s, p (w' s) = p w) (hp' : ∀ s, p' (ψ (w' s)) = p' (ψ w)) :
    RelAlg.relPair h' (ψ w) (fun s => ψ (w' s)) hp' = RelAlg.relPair h w w' hp := by
  refine Prod.ext (funext fun g => ?_) (funext fun s => ?_)
  · apply h'.inj
    show i' (extCocycle h' (ψ w) g.1) = i' (extCocycle h w g.1)
    rw [i_extCocycle, ← hψi, i_extCocycle, map_sub, hψρ]
  · apply h'.inj
    show i' (RelAlg.relB h' (ψ w) (fun s => ψ (w' s)) hp' s) = i' (RelAlg.relB h w w' hp s)
    rw [RelAlg.i_relB, ← hψi, RelAlg.i_relB, map_sub]

variable [IsTopologicalGroup P] (I : S → Subgroup P)

/-- **The relative class is natural** in maps of extensions inducing the identity on `M`. -/
theorem relClass_map (h : IsRepExt ρ ρE i p) (h' : IsRepExt ρ ρE' i' p') (ψ : E →ₗ[Λ] E')
    (hψi : ∀ m, ψ (i m) = i' m) (hψρ : ∀ g v, ψ (ρE g v) = ρE' g (ψ v)) (w : E) (w' : S → E)
    (hp : ∀ s, p (w' s) = p w) (hfix : ∀ s, ∀ τ ∈ I s, ρE τ (w' s) = w' s)
    (hcl : IsLocallyConstant (extCocycle h w)) (hp' : ∀ s, p' (ψ (w' s)) = p' (ψ w))
    (hfix' : ∀ s, ∀ τ ∈ I s, ρE' τ (ψ (w' s)) = ψ (w' s)) (hcl' : IsLocallyConstant (extCocycle h' (ψ w))) :
    RelAlg.relClass I h' (ψ w) (fun s => ψ (w' s)) hp' hfix' hcl' = RelAlg.relClass I h w w' hp hfix hcl :=
  congrArg (CurveCoh.H1c.mk ρ ⊤ I) (Subtype.ext (relPair_map h h' ψ hψi hψρ w w' hp hp'))

/-- `relClass_map` with the pushed boundary family given pointwise. -/
theorem relClass_map' (h : IsRepExt ρ ρE i p) (h' : IsRepExt ρ ρE' i' p') (ψ : E →ₗ[Λ] E')
    (hψi : ∀ m, ψ (i m) = i' m) (hψρ : ∀ g v, ψ (ρE g v) = ρE' g (ψ v)) (w : E) (w' : S → E) (w'' : S → E')
    (hw'' : ∀ s, w'' s = ψ (w' s)) (hp : ∀ s, p (w' s) = p w) (hfix : ∀ s, ∀ τ ∈ I s, ρE τ (w' s) = w' s)
    (hcl : IsLocallyConstant (extCocycle h w)) (hp'' : ∀ s, p' (w'' s) = p' (ψ w))
    (hfix'' : ∀ s, ∀ τ ∈ I s, ρE' τ (w'' s) = w'' s) (hcl' : IsLocallyConstant (extCocycle h' (ψ w))) :
    RelAlg.relClass I h' (ψ w) w'' hp'' hfix'' hcl' = RelAlg.relClass I h w w' hp hfix hcl := by
  obtain rfl : w'' = fun s => ψ (w' s) := funext hw''
  exact relClass_map I h h' ψ hψi hψρ w w' hp hfix hcl hp'' hfix'' hcl'

end Alg

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1b_S5a =====
section

/-!
# S4-EtArith-C1b, (S5) step (a): the two chart readings of one lift are conjugate under `trSep`

If `Spec S0` and `Spec S1` are the readings `c1gSigO j' η ℓ`, `c1gSigO i η ℓ` of one lift `ℓ` at `η̄` through the two
charts `j'`, `i` of an overlap `U'`, then `S1 ∘ trSep = trSep ∘ S0` (`c1g_trSep_sig`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFld
  RamanujanPetersson.EtCompact.GalTr

section S5a

/-- `c1gSigO` of `ℓ = Spec.map L` as a ring map: `S0 = sepO⁻¹ ∘ L ∘ sepO`. -/
theorem c1g_sigO_ring {U X : Scheme.{0}} (c : U ⟶ X) [IsOpenImmersion c] (y : U)
    (ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω))
    (L : CommRingCat.of (SeparableClosure (U.residueField y)) ⟶ CommRingCat.of (SeparableClosure (U.residueField y)))
    (hL : Spec.map L = ℓ)
    (S0 : SeparableClosure (X.residueField (c y)) ≃+* SeparableClosure (X.residueField (c y)))
    (H : Spec.map (CommRingCat.ofHom (S0 : SeparableClosure (X.residueField (c y)) →+*
      SeparableClosure (X.residueField (c y)))) = c1gSigO c y ℓ)
    (z : SeparableClosure (X.residueField (c y))) :
    S0 z = (sepO c y).symm (L.hom (sepO c y z)) := by
  subst hL
  have H2 : Spec.map (CommRingCat.ofHom (S0 : SeparableClosure (X.residueField (c y)) →+*
      SeparableClosure (X.residueField (c y)))) = Spec.map (CommRingCat.ofHom ((sepO c y).symm :
        SeparableClosure (U.residueField y) →+* SeparableClosure (X.residueField (c y)))) ≫ Spec.map L ≫
      Spec.map (CommRingCat.ofHom (sepO c y : SeparableClosure (X.residueField (c y)) →+*
        SeparableClosure (U.residueField y))) := H
  have H3 : Spec.map (CommRingCat.ofHom (S0 : SeparableClosure (X.residueField (c y)) →+*
      SeparableClosure (X.residueField (c y)))) = Spec.map (CommRingCat.ofHom (sepO c y :
        SeparableClosure (X.residueField (c y)) →+* SeparableClosure (U.residueField y)) ≫ L ≫
      CommRingCat.ofHom ((sepO c y).symm : SeparableClosure (U.residueField y) →+*
        SeparableClosure (X.residueField (c y)))) := by
    rw [H2, Spec.map_comp, Spec.map_comp, Category.assoc]
  exact congrArg (fun f => f.hom z) (Spec.map_injective H3)

/-- **Step (a)**: the chart readings `S0`, `S1` of one lift `ℓ` at `η̄` satisfy `S1 ∘ trSep = trSep ∘ S0`. -/
theorem c1g_trSep_sig (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
    {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
    (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i] (η : U')
    {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0) (h1 : i η = x1)
    (ℓ : Spec (CommRingCat.of (geomPtAt η).Ω) ⟶ Spec (CommRingCat.of (geomPtAt η).Ω))
    (S0 : SeparableClosure ((Spec (CommRingCat.of A0)).residueField x0) ≃+*
      SeparableClosure ((Spec (CommRingCat.of A0)).residueField x0))
    (S1 : SeparableClosure ((Spec (CommRingCat.of A)).residueField x1) ≃+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField x1))
    (H0 : HEq (Spec.map (CommRingCat.ofHom (S0 : SeparableClosure ((Spec (CommRingCat.of A0)).residueField x0) →+*
      SeparableClosure ((Spec (CommRingCat.of A0)).residueField x0)))) (c1gSigO j' η ℓ))
    (H1 : HEq (Spec.map (CommRingCat.ofHom (S1 : SeparableClosure ((Spec (CommRingCat.of A)).residueField x1) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField x1)))) (c1gSigO i η ℓ))
    (z : SeparableClosure ((Spec (CommRingCat.of A0)).residueField x0)) :
    S1 (trSep A0 A j' i η h0 h1 z) = trSep A0 A j' i η h0 h1 (S0 z) := by
  subst h0 h1
  have e0 := c1g_sigO_ring j' η ℓ _ (Spec.map_preimage ℓ) S0 (eq_of_heq H0)
  have e1 := c1g_sigO_ring i η ℓ _ (Spec.map_preimage ℓ) S1 (eq_of_heq H1)
  change S1 (chainSep j' i η z) = chainSep j' i η (S0 z)
  rw [e0, e1]
  simp only [chainSep, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]

end S5a

end RamanujanPetersson.Degeneration

end


end


