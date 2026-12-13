-- Prove2me | Definitions.hex_9c.hex_ed.Def_RPLib_FX_EtCupA_020
-- name    : RPLib_FX_EtCupA_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:32:06.966874+00:00
-- url     : https://prove2.me/theorems/9ced22fb-d782-5b84-90b0-8fedbca7a439
-- title:
--   The relative cup pairing of an open curve over a base, library file 020
-- statement:
--   File 020 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_SqProd`: S4-EtCup-A, part 7 (STALK framework): products and base changes of cartesian morphisms
--   * `S4.Def_RP_EtCupA_KKapA`: S4-EtCup-A, STALK (K1b, part A): the tensor factor of `kappaIso` under a `CptSq`
--   * `S4.Def_RP_EtCupA_KKapC`: S4-EtCup-A, STALK (K1b, part C): `kappaIso` commutes with `extS` of a `CptSq`
--   * `S4.Def_RP_EtCupA_MF`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso`
--   * `S4.Def_RP_EtCupA_MHk0`: S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`
--   * `S4.Def_RP_EtCupA_K5d`: S4-EtCup-A, STALK (K5): **`kunIso` commutes with base change**
--   * `S4.Def_RP_EtCupA_DC`: S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal
--   * `S4.Def_RP_EtCupA_DCf`: S4-EtCup-A, STALK (D-c, folded): the base change of the restriction to the diagonal
--   * `S4.Def_RP_EtCupA_K6a`: S4-EtCup-A, STALK (D'): naturality of the restriction to the diagonal
--   * `S4.Def_RP_EtCupA_K6c`: S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_14.hex_43.Def_RPLib_FX_EtCupA_002
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
import Definitions.hex_f1.hex_dd.Def_RPLib_FX_EtCupA_006
import Definitions.hex_b5.hex_8c.Def_RPLib_FX_EtCupA_007

/-!
# The relative cup pairing of an open curve over a base, library file 020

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

* `S4.Def_RP_EtCupA_SqProd`: S4-EtCup-A, part 7 (STALK framework): products and base changes of cartesian morphisms
* `S4.Def_RP_EtCupA_KKapA`: S4-EtCup-A, STALK (K1b, part A): the tensor factor of `kappaIso` under a `CptSq`
* `S4.Def_RP_EtCupA_KKapC`: S4-EtCup-A, STALK (K1b, part C): `kappaIso` commutes with `extS` of a `CptSq`
* `S4.Def_RP_EtCupA_MF`: S4-EtCup-A, STALK (K3, sheaf instance): base change of `keyIso`
* `S4.Def_RP_EtCupA_MHk0`: S4-EtCup-A, STALK (K3, part 1): tools for the class-calculus form of the base change of `keyIso`
* `S4.Def_RP_EtCupA_K5d`: S4-EtCup-A, STALK (K5): **`kunIso` commutes with base change**
* `S4.Def_RP_EtCupA_DC`: S4-EtCup-A, STALK (D-c): the sheaf-level base change of the restriction to the diagonal
* `S4.Def_RP_EtCupA_DCf`: S4-EtCup-A, STALK (D-c, folded): the base change of the restriction to the diagonal
* `S4.Def_RP_EtCupA_K6a`: S4-EtCup-A, STALK (D'): naturality of the restriction to the diagonal
* `S4.Def_RP_EtCupA_K6c`: S4-EtCup-A, STALK (K6): **the cup pairing commutes with base change**
-/

set_option autoImplicit false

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

/-- **The product of two cartesian morphisms** over the same `gB`. -/
def prod {X₂' X₂ : Scheme.{u}} {f₂' : X₂' ⟶ B'} {f₂ : X₂ ⟶ B} {c₂' : Cpt f₂'} {c₂ : Cpt f₂}
    (q₂ : CptSq c₂' c₂ gB) : CptSq (c'.prod c₂') (c.prod c₂) gB where
  gX := pullback.map f' f₂' f f₂ q.gX q₂.gX gB q.hX q₂.hX
  gZ := pullback.map (c'.i ≫ c'.fbar) (c₂'.i ≫ c₂'.fbar) (c.i ≫ c.fbar) (c₂.i ≫ c₂.fbar) q.gZ q₂.gZ gB
    q.hZ q₂.hZ
  gP := pullback.map c'.fbar c₂'.fbar c.fbar c₂.fbar q.gP q₂.gP gB q.hf q₂.hf
  pbj := isPullback_pullbackMap q.pbj q₂.pbj q.hZ q₂.hZ q.hX q₂.hX
    ((Category.comp_id _).trans c'.comm') ((Category.comp_id _).trans c₂'.comm')
    ((Category.comp_id _).trans c.comm') ((Category.comp_id _).trans c₂.comm')
  pbi := isPullback_pullbackMap q.pbi q₂.pbi q.hf q₂.hf q.hZ q₂.hZ (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  hf := by
    change (pullback.snd c'.fbar c₂'.fbar ≫ c₂'.fbar) ≫ gB =
      pullback.map c'.fbar c₂'.fbar c.fbar c₂.fbar q.gP q₂.gP gB q.hf q₂.hf ≫
        pullback.snd c.fbar c₂.fbar ≫ c₂.fbar
    rw [Category.assoc, q₂.hf, pullback.lift_snd_assoc, Category.assoc]

/-- **The base change of a cartesian morphism** along a square `g' ≫ gB = gY ≫ g`. -/
def bc {Y' Y : Scheme.{u}} {g' : Y' ⟶ B'} {g : Y ⟶ B} (gY : Y' ⟶ Y) (hY : g' ≫ gB = gY ≫ g) :
    CptSq (c'.baseChange g') (c.baseChange g) gY where
  gX := pullback.map f' g' f g q.gX gY gB q.hX hY
  gZ := pullback.map (c'.i ≫ c'.fbar) g' (c.i ≫ c.fbar) g q.gZ gY gB q.hZ hY
  gP := pullback.map c'.fbar g' c.fbar g q.gP gY gB q.hf hY
  pbj := isPullback_pullbackMap q.pbj (IsPullback.id_vert gY) q.hZ hY q.hX hY
    ((Category.comp_id _).trans c'.comm') ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans c.comm') ((Category.comp_id _).trans (Category.id_comp _).symm)
  pbi := isPullback_pullbackMap q.pbi (IsPullback.id_vert gY) q.hf hY q.hZ hY (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  hf := by
    change pullback.snd c'.fbar g' ≫ gY = pullback.map c'.fbar g' c.fbar g q.gP gY gB q.hf hY ≫
      pullback.snd c.fbar g
    rw [pullback.lift_snd]

end CptSq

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

end Gen

namespace CptSq

variable {X' B' X B : Scheme.{u}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB)

/-- **The `j`-square identity**: the base change of `lam⁻¹ ≫ j_!(F ◁ kappaE)` on `c'.Z`, through
`pullLshSq q.pbj`. -/
theorem kapSq_core (F : EtSh Λ X) (L : EtSh Λ B)
    [IsIso (lam c.j F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)))]
    [IsIso (lam c'.j ((pull q.gX Λ).obj F) ((pull q.gZ Λ).obj ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))))]
    [IsIso (lam c'.j ((pull q.gX Λ).obj F)
      ((pull c'.i Λ).obj ((pull c'.fbar Λ).obj ((pull gB Λ).obj L))))] :
    pullTensMap Λ q.gZ ((lsh c.j Λ).obj F) ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)) ≫
      ((pullLshSq q.pbj F).hom ▷ (pull q.gZ Λ).obj ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))) ≫
      ((lsh c'.j Λ).obj ((pull q.gX Λ).obj F) ◁ (tIsoS Λ q L).hom) ≫
      inv (lam c'.j ((pull q.gX Λ).obj F) ((pull c'.i Λ).obj ((pull c'.fbar Λ).obj ((pull gB Λ).obj L)))) ≫
      (lsh c'.j Λ).map ((pull q.gX Λ).obj F ◁ (kappaE Λ c' ((pull gB Λ).obj L)).hom) =
    (pull q.gZ Λ).map (inv (lam c.j F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))) ≫
        (lsh c.j Λ).map (F ◁ (kappaE Λ c L).hom)) ≫
      (pullLshSq q.pbj (F ⊗ (pull f Λ).obj L)).hom ≫ (lsh c'.j Λ).map (bcTensS Λ q F L) := by
  have hc1 : IsIso ((lshCell Λ c.j q.gZ q.gX c'.j q.pbj.w).app F) := by
    rw [← pullLshSq_inv_eq q.pbj F]; infer_instance
  have hc2 : ∀ G : EtSh Λ X, IsIso ((lshCell Λ c.j q.gZ q.gX c'.j q.pbj.w).app G) := by
    intro G; rw [← pullLshSq_inv_eq q.pbj G]; infer_instance
  have e1 : (pullLshSq q.pbj F).hom = inv ((lshCell Λ c.j q.gZ q.gX c'.j q.pbj.w).app F) :=
    IsIso.eq_inv_of_hom_inv_id (by rw [← pullLshSq_inv_eq q.pbj F, Iso.inv_hom_id])
  have e2 : ∀ G : EtSh Λ X, (pullLshSq q.pbj G).hom =
      inv ((lshCell Λ c.j q.gZ q.gX c'.j q.pbj.w).app G) := fun G =>
    IsIso.eq_inv_of_hom_inv_id (by rw [← pullLshSq_inv_eq q.pbj G, Iso.inv_hom_id])
  rw [e1, reassoc_of% (inv_lam_natural_N (j := c'.j) (F := (pull q.gX Λ).obj F) (χ := (tIsoS Λ q L).hom)),
    reassoc_of% (lamCell_inv c.j q.gZ q.gX c'.j q.pbj.w F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))),
    e2 (F ⊗ (pull f Λ).obj L)]
  have nat := (lshCell Λ c.j q.gZ q.gX c'.j q.pbj.w).naturality (F ◁ (kappaE Λ c L).hom)
  rw [Functor.comp_map, Functor.comp_map] at nat
  have nat' : inv ((lshCell Λ c.j q.gZ q.gX c'.j q.pbj.w).app
        (F ⊗ (pull c.j Λ).obj ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)))) ≫
      (lsh c'.j Λ).map ((pull q.gX Λ).map (F ◁ (kappaE Λ c L).hom)) =
      (pull q.gZ Λ).map ((lsh c.j Λ).map (F ◁ (kappaE Λ c L).hom)) ≫
        inv ((lshCell Λ c.j q.gZ q.gX c'.j q.pbj.w).app (F ⊗ (pull f Λ).obj L)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact nat
  rw [Functor.map_comp_assoc (pull q.gZ Λ), ← reassoc_of% nat',
    ← Functor.map_comp (lsh c'.j Λ) ((pull q.gX Λ).map (F ◁ (kappaE Λ c L).hom)) (bcTensS Λ q F L),
    ← kapSq_inner q F L]
  simp only [Functor.map_comp, Category.assoc]

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_KKapC =====
section

/-!
# S4-EtCup-A, STALK (K1b, part C): `kappaIso` commutes with `extS` of a `CptSq`

**`kapSq_ext`** (the `CptSq` form of C4's `kapBC_ext`): for `q : CptSq c' c gB`,
`projTc(gP, gB) ≫ (extS F ▷ _) ≫ κ_{c'}(gX^*F, gB^*L) = gP^*(κ_c(F, L)) ≫ extS (F ⊗ f^*L) ≫ c'.ext(bcTensS)`.
Proof as in C4: the `i`-part by `kc_pbc_assoc` (C4 `projCell_bcCell`, any square; `pullPushSq_hom_eq`), the
`j`-part by `kapSq_core` (`lamCell`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsAlgClosed K]

namespace CptSq

variable {X' B' X B : Scheme.{u}} {f' : X' ⟶ B'} {f : X ⟶ B} {c' : Cpt f'} {c : Cpt f} {gB : B' ⟶ B}
  (q : CptSq c' c gB) (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]
  (gP' : c'.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP']

/-- **`kappaIso` commutes with `extS`**. -/
theorem kapSq_ext (F : EtSh Λ X) (L : EtSh Λ B) :
    (projTc Λ q.gP gB c.fbar c'.fbar q.hf L).app ((c.ext Λ).obj F) ≫
      ((q.extS Λ).hom.app F ▷ (pull c'.fbar Λ).obj ((pull gB Λ).obj L)) ≫
      (kappaIso c' gP' ((pull q.gX Λ).obj F) ((pull gB Λ).obj L)).hom =
    (pull q.gP Λ).map (kappaIso c gP F L).hom ≫ (q.extS Λ).hom.app (F ⊗ (pull f Λ).obj L) ≫
      (c'.ext Λ).map (bcTensS Λ q F L) := by
  have := isIso_lam c.j (c.i ≫ gP) F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))
  have := isIso_lam c'.j (c'.i ≫ gP') ((pull q.gX Λ).obj F)
    ((pull c'.i Λ).obj ((pull c'.fbar Λ).obj ((pull gB Λ).obj L)))
  have := isIso_lam c'.j (c'.i ≫ gP') ((pull q.gX Λ).obj F)
    ((pull q.gZ Λ).obj ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)))
  have core := kapSq_core q F L
  rw [tIsoS, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom] at core
  rw [projTc_app, extS_hom_app, extS_hom_app, kappaIso_hom, kappaIso_hom, pullPushSq_hom_eq,
    pullPushSq_hom_eq]
  rw [Category.assoc, comp_whiskerRight, Category.assoc, Functor.map_comp, Functor.map_comp]
  rw [Category.assoc, Category.assoc, Category.assoc]
  erw [whisker_exchange_assoc, whisker_exchange_assoc]
  erw [kc_pnL_assoc c'.i (L := (pull q.gP Λ).obj ((pull c.fbar Λ).obj L))
    (L' := (pull c'.fbar Λ).obj ((pull gB Λ).obj L))
    ((Mate.sqQ q.gP gB c.fbar c'.fbar q.hf).inv.app L)
    ((lsh c'.j Λ).obj ((pull q.gX Λ).obj F))]
  erw [kc_natR_assoc' (push c'.i Λ) ((pull q.gP Λ).obj ((pull c.fbar Λ).obj L)) _
    (projCell Λ c'.i ((pull q.gP Λ).obj ((pull c.fbar Λ).obj L)))
    (A := (pull q.gZ Λ).obj ((lsh c.j Λ).obj F))
    (A' := (lsh c'.j Λ).obj ((pull q.gX Λ).obj F))
    ((pullLshSq q.pbj F).hom)]
  erw [kc_pbc_assoc c.i q.gZ q.gP c'.i q.pbi.w.symm ((pull c.fbar Λ).obj L) ((lsh c.j Λ).obj F)]
  rw [kc_natC_assoc (push c.i Λ) (pull q.gP Λ) (pull q.gZ Λ) (push c'.i Λ)
    (bcCell Λ q.gZ q.gP c.i c'.i q.pbi.w.symm) ((lsh c.j Λ).map (F ◁ (kappaE Λ c L).hom))]
  rw [kc_natC_assoc (push c.i Λ) (pull q.gP Λ) (pull q.gZ Λ) (push c'.i Λ)
    (bcCell Λ q.gZ q.gP c.i c'.i q.pbi.w.symm)
    (inv (lam c.j F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))))]
  refine kc_pre2 _ _ ?_
  refine kc_pmap54 (push c'.i Λ) ?_
  rw [Category.assoc]
  conv_lhs =>
    arg 2
    erw [kc_wxc2 (pull c.i Λ) (pull q.gZ Λ) ((pull c.fbar Λ).obj L)
      (Z := (pull q.gP Λ ⋙ pull c'.i Λ).obj ((pull c.fbar Λ).obj L))
      (Z' := (pull c'.i Λ).obj ((pull c'.fbar Λ).obj ((pull gB Λ).obj L)))
      ((pullLshSq q.pbj F).hom)
      ((Mate.sqQ q.gZ q.gP c.i c'.i q.pbi.w.symm).inv.app ((pull c.fbar Λ).obj L))
      ((pull c'.i Λ).map ((Mate.sqQ q.gP gB c.fbar c'.fbar q.hf).inv.app L))]
  rw [← Functor.map_comp_assoc (pull q.gZ Λ)]
  -- the `tIsoS` body carries its own proof `tIsoS._proof_1 q` of the `i`-square; the goal carries
  -- `q.pbi.w.symm`. Kernel rule (s10): never let two different proofs meet under `.inv.app` (the kernel
  -- unfolds the whole mate); switch them by proof irrelevance at the `Mate.sqQ` level instead.
  have hM : ∀ p p' : c'.i ≫ q.gP = q.gZ ≫ c.i,
      Mate.sqQ (Λ := Λ) q.gZ q.gP c.i c'.i p = Mate.sqQ q.gZ q.gP c.i c'.i p' := fun _ _ => rfl
  rw [hM _ q.pbi.w.symm] at core
  exact core

end CptSq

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

variable (q2 : CptSq d' d h)

theorem mapJ_sq {A' A : Scheme.{0}} (p' : A' ⟶ S') (p : A ⟶ S) (a : A' ⟶ A) (hp : p' ≫ h = a ≫ p)
    (hr : (d'.i ≫ d'.fbar) ≫ h = q2.gZ ≫ d.i ≫ d.fbar) (hX : g' ≫ h = q2.gX ≫ g) :
    mapJ d' p' ≫ pullback.map p' (d'.i ≫ d'.fbar) p (d.i ≫ d.fbar) a q2.gZ h hp hr =
      pullback.map p' g' p g a q2.gX h hp hX ≫ mapJ d p := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pbMap_fst, mapJ_fst, pbMap_fst, mapJ_fst_assoc]
  · rw [Category.assoc, Category.assoc, pbMap_snd, mapJ_snd, pbMap_snd_assoc, mapJ_snd_assoc, q2.pbj.w]

theorem iD_sq (q1 : CptSq c0' c0 h) (hr : (d'.i ≫ d'.fbar) ≫ h = q2.gZ ≫ d.i ≫ d.fbar) :
    iD c0' d' ≫ pullback.map c0'.fbar d'.fbar c0.fbar d.fbar q1.gP q2.gP h q1.hf q2.hf =
      pullback.map c0'.fbar (d'.i ≫ d'.fbar) c0.fbar (d.i ≫ d.fbar) q1.gP q2.gZ h q1.hf hr ≫ iD c0 d := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pbMap_fst, iD_fst, pbMap_fst, iD_fst_assoc]
  · rw [Category.assoc, Category.assoc, pbMap_snd, iD_snd, pbMap_snd_assoc, iD_snd_assoc, q2.pbi.w]

end Geo

variable (q1 : CptSq c0' c0 h) (q2 : CptSq d' d h)

/-- The product morphism, over `q2.gP : d'.P ⟶ d.P`. -/
def sqKP : CptSq (cptP c0' d') (cptP c0 d) q2.gP where
  gX := (q1.prod q2).gX
  gZ := (q1.prod q2).gZ
  gP := (q1.prod q2).gP
  pbj := (q1.prod q2).pbj
  pbi := (q1.prod q2).pbi
  hf := (pbMap_snd _ _ _ _ _ _ _ q1.hf q2.hf).symm

theorem sqKP_hk : (q1.bc q2.gX q2.hX).gX = (sqKP q1 q2).gX := rfl

theorem sqKP_hZ : (sqK c0' d').gZ ≫ (sqKP q1 q2).gZ = (q1.bc q2.gX q2.hX).gZ ≫ (sqK c0 d).gZ := by
  have h1 := mapJ_sq q2 (c0'.i ≫ c0'.fbar) (c0.i ≫ c0.fbar) q1.gZ q1.hZ q2.hZ q2.hX
  change (mapJ d' (c0'.i ≫ c0'.fbar) ≫ 𝟙 _) ≫ pullback.map (c0'.i ≫ c0'.fbar) (d'.i ≫ d'.fbar) (c0.i ≫ c0.fbar)
    (d.i ≫ d.fbar) q1.gZ q2.gZ h q1.hZ q2.hZ = pullback.map (c0'.i ≫ c0'.fbar) g' (c0.i ≫ c0.fbar) g q1.gZ q2.gX h
    q1.hZ q2.hX ≫ mapJ d (c0.i ≫ c0.fbar) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, h1]

theorem sqKP_hP : (sqK c0' d').gP ≫ (sqKP q1 q2).gP = (q1.bc q2.gX q2.hX).gP ≫ (sqK c0 d).gP := by
  have h1 := mapJ_sq q2 c0'.fbar c0.fbar q1.gP q1.hf q2.hZ q2.hX
  have h2 := iD_sq q2 q1 q2.hZ
  change (mapJ d' c0'.fbar ≫ iD c0' d') ≫ pullback.map c0'.fbar d'.fbar c0.fbar d.fbar q1.gP q2.gP h q1.hf q2.hf =
    pullback.map c0'.fbar g' c0.fbar g q1.gP q2.gX h q1.hf q2.hX ≫ mapJ d c0.fbar ≫ iD c0 d
  rw [Category.assoc, h2, reassoc_of% h1]

end RamanujanPetersson.EtCupA

end

end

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

section KeyP

end KeyP

section Geo

variable {S S' X0 X0' Y Y' : Scheme.{0}} {f0 : X0 ⟶ S} {f0' : X0' ⟶ S'} {g : Y ⟶ S} {g' : Y' ⟶ S'}
  {c0 : Cpt f0} {c0' : Cpt f0'} {d : Cpt g} {d' : Cpt g'} {h : S' ⟶ S} (q1 : CptSq c0' c0 h) (q2 : CptSq d' d h)
  {Λ : Type} [CommRing Λ]

theorem prodPr_sq : prodPr c0' d' ≫ q2.gP = (q1.prod q2).gP ≫ prodPr c0 d :=
  (pbMap_snd _ _ _ _ _ _ _ q1.hf q2.hf).symm

variable (F : EtSh Λ (pullback f0 g)) {F' : EtSh Λ (pullback f0' g')} (ψ : (pull (q1.prod q2).gX Λ).obj F ⟶ F')

/-- The base change of `R^n f_!` with the coefficient map `ψ`. -/
def midBc (n : ℕ) : (pull q2.gX Λ).obj (((c0.baseChange g).Rshriek Λ n).obj F) ⟶
    ((c0'.baseChange g').Rshriek Λ n).obj F' :=
  ((q1.bc q2.gX q2.hX).bcS Λ n).app F ≫
    ((c0'.baseChange g').Rshriek Λ n).map ((pullCongr Λ (sqKP_hk q1 q2)).hom.app F ≫ ψ)

end Geo

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K5d =====
section

/-!
# S4-EtCup-A, STALK (K5): **`kunIso` commutes with base change**

* `KunHyp`: the hypotheses of the Künneth row in degree one;
* `prodGX_fst`, `prodGX_snd`: the projections of `(q1.prod q2).gX`;
* **`kunIso_bc`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

section Geo

variable {S S' X1 X1' X2 X2' : Scheme.{0}} {f1 : X1 ⟶ S} {f1' : X1' ⟶ S'} {f2 : X2 ⟶ S} {f2' : X2' ⟶ S'}
  {c1 : Cpt f1} {c1' : Cpt f1'} {c2 : Cpt f2} {c2' : Cpt f2'} {g : S' ⟶ S} (q1 : CptSq c1' c1 g) (q2 : CptSq c2' c2 g)

theorem prodGX_fst : (q1.prod q2).gX ≫ pullback.fst f1 f2 = pullback.fst f1' f2' ≫ q1.gX :=
  pbMap_fst _ _ _ _ _ _ g q1.hX q2.hX

theorem prodGX_snd : (q1.prod q2).gX ≫ pullback.snd f1 f2 = pullback.snd f1' f2' ≫ q2.gX :=
  pbMap_snd _ _ _ _ _ _ g q1.hX q2.hX

variable (Λ : Type) [CommRing Λ]

/-- `boxSq` for the product of two cartesian morphisms. -/
def boxP (K1 : EtSh Λ X1) (K2 : EtSh Λ X2) : (pull (q1.prod q2).gX Λ).obj (boxT Λ K1 K2) ⟶
    boxT Λ ((pull q1.gX Λ).obj K1) ((pull q2.gX Λ).obj K2) :=
  boxSq Λ q1.gX q2.gX (q1.prod q2).gX (prodGX_fst q1 q2) (prodGX_snd q1 q2) K1 K2

end Geo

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

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

section Ext

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem diagP_ext (E : EtSh Λ (pullback f f)) :
    diagP Λ c E ≫ (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) ((pull (dg f) Λ).obj E)).hom =
      (push (c.prod c).i Λ).map (CategoryStruct.comp (X := (lsh (c.prod c).j Λ).obj E)
        ((pullAdj (dZ c) Λ).unit.app ((lsh (c.prod c).j Λ).obj E))
        ((push (dZ c) Λ).map (pullLshSq (isPullback_dX c) E).hom)) ≫
      (pushCompIso' Λ (dZ c) (c.prod c).i (c.i ≫ dP c) (dZ_i c).symm).hom.app
        ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E)) ≫
      (pushCompIso Λ c.i (dP c)).inv.app ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E)) := by
  rw [extPA_hom]
  unfold diagP
  rw [Category.assoc, Category.assoc, pci'_eq_gen (dZ_i c).symm]

end Ext

section DC

variable {Λ : Type} [CommRing Λ] {X B X' B' : Scheme.{0}} {f : X ⟶ B} {f' : X' ⟶ B'} {c : Cpt f}
  {c' : Cpt f'} {gB : B' ⟶ B} (q : CptSq c' c gB)

theorem wdP : dP c' ≫ (q.prod q).gP = q.gP ≫ dP c := diag_gXX q.gP gB q.hf

theorem wdZ : dZ c' ≫ (q.prod q).gZ = q.gZ ≫ dZ c := diag_gXX q.gZ gB q.hZ

theorem hdg : q.gX ≫ dg f = dg f' ≫ (q.prod q).gX := (diag_gXX q.gX gB q.hX).symm

variable (Λ) in
/-- **D-c, normal form** (the `pasteP` instance): the base change of the restriction to the diagonal, with
`G = c.j_! Δ^* E`, `A = cc.j_! E`, `T = c'.j_! Δ'^* qq.gX^* E`; `diagP_ext`, `extS_hom_app'`, `ext_map_eq` and
`app_ext_obj` turn the morphisms of the folded form `qq.gP^*(diagP c E ≫ extPA) ≫ bcCell ≫ dP'_*(extS ≫ c'.ext(diagPull))
= qq.extS ≫ diagP c' ≫ extPA'` into these. -/
theorem diagC_norm (E : EtSh Λ (pullback f f)) :
    (pull (q.prod q).gP Λ).map ((push (c.prod c).i Λ).map (CategoryStruct.comp
        (X := (lsh (c.prod c).j Λ).obj E) ((pullAdj (dZ c) Λ).unit.app ((lsh (c.prod c).j Λ).obj E))
          ((push (dZ c) Λ).map (pullLshSq (isPullback_dX c) E).hom)) ≫
        (pushCompIso' Λ (dZ c) (c.prod c).i (c.i ≫ dP c) (dZ_i c).symm).hom.app
          ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E)) ≫
        (pushCompIso Λ c.i (dP c)).inv.app ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E))) ≫
      (bcCell Λ q.gP (q.prod q).gP (dP c) (dP c') (wdP q)).app
        ((push c.i Λ).obj ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E))) ≫
      (push (dP c') Λ).map ((bcCell Λ q.gZ q.gP c.i c'.i q.pbi.w.symm).app
          ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E)) ≫
        (push c'.i Λ).map ((pullLshSq q.pbj ((pull (dg f) Λ).obj E)).hom ≫
          (lsh c'.j Λ).map (diagPull Λ q.gX (q.prod q).gX (hdg q) E))) =
    (bcCell Λ (q.prod q).gZ (q.prod q).gP (c.prod c).i (c'.prod c').i (q.prod q).pbi.w.symm).app
        ((lsh (c.prod c).j Λ).obj E) ≫
      (push (c'.prod c').i Λ).map ((pullLshSq (q.prod q).pbj E).hom ≫ CategoryStruct.comp
        (X := (lsh (c'.prod c').j Λ).obj ((pull (q.prod q).gX Λ).obj E))
          ((pullAdj (dZ c') Λ).unit.app ((lsh (c'.prod c').j Λ).obj ((pull (q.prod q).gX Λ).obj E)))
          ((push (dZ c') Λ).map (pullLshSq (isPullback_dX c') ((pull (q.prod q).gX Λ).obj E)).hom)) ≫
      (pushCompIso' Λ (dZ c') (c'.prod c').i (c'.i ≫ dP c') (dZ_i c').symm).hom.app
        ((lsh c'.j Λ).obj ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E))) ≫
      (pushCompIso Λ c'.i (dP c')).inv.app
        ((lsh c'.j Λ).obj ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E))) :=
  pasteP (Λ := Λ) c.i (dZ c) (dP c) (c.prod c).i (dZ_i c).symm c'.i (dZ c') (dP c')
    (c'.prod c').i (dZ_i c').symm q.gZ q.gP (q.prod q).gZ (q.prod q).gP q.pbi.w.symm (wdP q) (wdZ q)
    (q.prod q).pbi.w.symm _ _ _ _
    (cubeZu_gen (Λ := Λ) (c.prod c).j c.j (c'.prod c').j c'.j (isPullback_dX c) q.pbj
      (q.prod q).pbj (isPullback_dX c') (hdg q) (wdZ q) E (diagPull Λ q.gX (q.prod q).gX (hdg q) E) rfl)

end DC

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_DCf =====
section

/-!
# S4-EtCup-A, STALK (D-c, folded): the base change of the restriction to the diagonal

**`diagC`**: `qq.gP^*(diagP c E ≫ extPA) ≫ bcCell ≫ dP'_*(extS ≫ c'.ext(diagPull)) = qq.extS ≫ diagP c' ≫ extPA'`.
The morphisms are brought to the normal form of `diagC_norm` by `rw` with `diagP_ext`, `extS_hom_app'`,
`ext_map_eq`, `app_ext_obj`; the two sides then differ only in implicit objects of compositions, so the
morphisms are first generalized to variables (the kernel then never unfolds them) and `diagC_norm` closes the goal.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

variable {Λ : Type} [CommRing Λ] {X B X' B' : Scheme.{0}} {f : X ⟶ B} {f' : X' ⟶ B'} {c : Cpt f}
  {c' : Cpt f'} {gB : B' ⟶ B} (q : CptSq c' c gB)

variable (Λ) in
/-- **D-c**: the sheaf-level base change identity for the restriction to the diagonal. -/
theorem diagC (E : EtSh Λ (pullback f f)) :
    (pull (q.prod q).gP Λ).map (diagP Λ c E ≫
        (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) ((pull (dg f) Λ).obj E)).hom) ≫
      (bcCell Λ q.gP (q.prod q).gP (dP c) (dP c') (wdP q)).app ((c.ext Λ).obj ((pull (dg f) Λ).obj E)) ≫
      (push (dP c') Λ).map ((q.extS Λ).hom.app ((pull (dg f) Λ).obj E) ≫
        (c'.ext Λ).map (diagPull Λ q.gX (q.prod q).gX (hdg q) E)) =
    ((q.prod q).extS Λ).hom.app E ≫ diagP Λ c' ((pull (q.prod q).gX Λ).obj E) ≫
      (c'.extPushAlongIso (dP c') (c'.prod c').fbar (dP_fbar c')
        ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E))).hom := by
  have h := diagC_norm Λ q E
  rw [diagP_ext c, diagP_ext c', app_ext_obj c, extS_hom_app' q, extS_hom_app' (q.prod q), ext_map_eq c']
  simp only [Category.assoc]
  rw [← Functor.map_comp (push c'.i Λ), ← Functor.map_comp_assoc (push (c'.prod c').i Λ)]
  generalize CategoryStruct.comp (X := (lsh (c.prod c).j Λ).obj E)
    ((pullAdj (dZ c) Λ).unit.app ((lsh (c.prod c).j Λ).obj E))
    ((push (dZ c) Λ).map (pullLshSq (isPullback_dX c) E).hom) = n at h ⊢
  generalize (pushCompIso' Λ (dZ c) (c.prod c).i (c.i ≫ dP c) (dZ_i c).symm).hom.app
    ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E)) = p₁ at h ⊢
  generalize (pushCompIso Λ c.i (dP c)).inv.app ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E)) = p₂ at h ⊢
  generalize (bcCell Λ q.gP (q.prod q).gP (dP c) (dP c') (wdP q)).app
    ((push c.i Λ).obj ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E))) = b₁ at h ⊢
  generalize (bcCell Λ q.gZ q.gP c.i c'.i q.pbi.w.symm).app
    ((lsh c.j Λ).obj ((pull (dg f) Λ).obj E)) = b₂ at h ⊢
  generalize (pullLshSq q.pbj ((pull (dg f) Λ).obj E)).hom ≫
    (lsh c'.j Λ).map (diagPull Λ q.gX (q.prod q).gX (hdg q) E) = m at h ⊢
  generalize (bcCell Λ (q.prod q).gZ (q.prod q).gP (c.prod c).i (c'.prod c').i (q.prod q).pbi.w.symm).app
    ((lsh (c.prod c).j Λ).obj E) = b₃ at h ⊢
  generalize (pullLshSq (q.prod q).pbj E).hom = k at h ⊢
  generalize CategoryStruct.comp (X := (lsh (c'.prod c').j Λ).obj ((pull (q.prod q).gX Λ).obj E))
    ((pullAdj (dZ c') Λ).unit.app ((lsh (c'.prod c').j Λ).obj ((pull (q.prod q).gX Λ).obj E)))
    ((push (dZ c') Λ).map (pullLshSq (isPullback_dX c') ((pull (q.prod q).gX Λ).obj E)).hom) = n₁ at h ⊢
  generalize (pushCompIso' Λ (dZ c') (c'.prod c').i (c'.i ≫ dP c') (dZ_i c').symm).hom.app
    ((lsh c'.j Λ).obj ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E))) = p₃ at h ⊢
  generalize (pushCompIso Λ c'.i (dP c')).inv.app
    ((lsh c'.j Λ).obj ((pull (dg f') Λ).obj ((pull (q.prod q).gX Λ).obj E))) = p₄ at h ⊢
  exact h

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_K6a =====
section

/-!
# S4-EtCup-A, STALK (D'): naturality of the restriction to the diagonal

* `diagA_nat`: naturality of `diagP`, followed by the change of ambient;
* **`diagRes_nat`**: `R^q (f ×_B f)_!(φ) ≫ diagRes = diagRes ≫ R^q f_!(Δ^*φ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

-- the atomic instance terms of `Def_RP_EtCupA_Diag`
attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

theorem diagA_nat {E E' : EtSh Λ (pullback f f)} (φ : E ⟶ E') :
    (push (c.prod c).i Λ).map ((lsh (c.prod c).j Λ).map φ) ≫
        (diagP Λ c E' ≫ (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) ((pull (dg f) Λ).obj E')).hom) =
      (diagP Λ c E ≫ (c.extPushAlongIso (dP c) (c.prod c).fbar (dP_fbar c) ((pull (dg f) Λ).obj E)).hom) ≫
        (push (dP c) Λ).map ((push c.i Λ).map ((lsh c.j Λ).map ((pull (dg f) Λ).map φ))) := by
  rw [diagP_ext, diagP_ext]
  exact diagA_alg (push (c.prod c).i Λ) (push (dZ c) Λ) (pull (dZ c) Λ) _ _ _ _
    ((pullAdj (dZ c) Λ).unit.naturality _) _ _ (pullLshSq_hom_nat (isPullback_dX c) φ) _ _ _
    ((pushCompIso' Λ (dZ c) (c.prod c).i (c.i ≫ dP c) (dZ_i c).symm).hom.naturality _) _ _ _
    ((pushCompIso Λ c.i (dP c)).inv.naturality _)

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.EtMV

section Diag

variable {Λ : Type} [CommRing Λ] {S S' X X' : Scheme.{0}} {f : X ⟶ S} {f' : X' ⟶ S'} {c : Cpt f} {c' : Cpt f'}
  {g : S' ⟶ S} (q : CptSq c' c g)

theorem boxP_eq_boxPull (F G : EtSh Λ X) :
    boxP q q Λ F G = boxPull Λ q.gX (q.prod q).gX (prodGX_fst q q) (prodGX_snd q q) F G := rfl

end Diag

end RamanujanPetersson.EtCupA

end

end


