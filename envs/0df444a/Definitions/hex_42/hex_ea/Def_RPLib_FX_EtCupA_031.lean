-- Prove2me | Definitions.hex_42.hex_ea.Def_RPLib_FX_EtCupA_031
-- name    : RPLib_FX_EtCupA_031
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:47:14.5923+00:00
-- url     : https://prove2.me/theorems/42ea6d84-fd5f-50e7-9a11-1805541f2649
-- title:
--   The relative cup pairing of an open curve over a base, library file 031
-- statement:
--   File 031 of the library for the relative cup product pairing of an open curve over a base: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupA_KProj`: S4-EtCup-A, STALK (K1c): the projection morphism commutes with `bcS` of a `CptSq`
--   * `S4.Def_RP_EtCupA_KPIso`: S4-EtCup-A, STALK (K1d): the projection-formula isomorphism commutes with `bcS` of a `CptSq`
--
--   **Formalization note.** One file of a library formalizing the relative cup product pairing of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$: for $f : U \to S$ with $U$ open in $\mathbb A^1_S$ and a sheaf $F$ on $U$ with $R^q f_! F = 0$ for $q \ne 1$ and free stalks, the pairing $R^1 f_! F \otimes R^1 f_!(F^\vee) \to \Lambda(-1)$ (`cupRel`) is the composite of the Künneth isomorphism, the restriction to the diagonal, the evaluation and the trace; `a4map` is its adjoint and `cupAbs` the same pairing for the affine line over $K$. The result is that for lisse $F$ the fibre of `cupRel` at a rational point of $S$ is `cupAbs` of the fibre of $F$ (`cupRel_stalk_lisse`), proved by base change compatibilities of the Künneth isomorphism, of the diagonal restriction, of the evaluation and of the trace. It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_Degen_*`, `RPLib_FX_FourB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_d9.hex_9e.Def_RPLib_FX_EtCupA_010
import Definitions.hex_09.hex_1f.Def_RPLib_FX_EtCupA_014
import Definitions.hex_f0.hex_a6.Def_RPLib_FX_EtCupA_017
import Definitions.hex_9c.hex_ed.Def_RPLib_FX_EtCupA_020

/-!
# The relative cup pairing of an open curve over a base, library file 031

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

* `S4.Def_RP_EtCupA_KProj`: S4-EtCup-A, STALK (K1c): the projection morphism commutes with `bcS` of a `CptSq`
* `S4.Def_RP_EtCupA_KPIso`: S4-EtCup-A, STALK (K1d): the projection-formula isomorphism commutes with `bcS` of a `CptSq`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupA_KProj =====
section

/-!
# S4-EtCup-A, STALK (K1c): the projection morphism commutes with `bcS` of a `CptSq`

**`projMor_bcS`** (the `CptSq` form of C4's `projMor_bcMor`): for `q : CptSq c' c gB`,
`pullTensMap gB ≫ (bcS q n F ▷ gB^*L) ≫ projMor c' (gB^*L) n (gX^*F) =
gB^*(projMor c L n F) ≫ bcS q n (F ⊗ f^*L) ≫ R^n_!(c')(bcTensS q F L)`.
Proof as in C4 (`projMor_bcMor_rd`): unfold `projMorR` and `bcSR` and assemble `projGen_natural`,
`projGen_bcMorSq`, `bcMorSq_natural` and `kapSq_ext` with `kc_bcAlg`.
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

/-- `bcS_app` for `bcSR`. -/
theorem bcSR_eq (n : ℕ) (F : EtSh Λ X) :
    q.bcSR n F = bcMorSq Λ q.gP gB c.fbar c'.fbar q.hf n ((c.ext Λ).obj F) ≫
      ((push c'.fbar Λ).rightDerived n).map (X := (pull q.gP Λ).obj ((c.ext Λ).obj F))
        (Y := (c'.ext Λ).obj ((pull q.gX Λ).obj F)) ((q.extS Λ).hom.app F) :=
  bcS_app q n F

/-- **`projMor` commutes with `bcS`, derived-functor types** (`projMorR`, `bcSR`). -/
theorem projMor_bcS_rd (L : EtSh Λ B) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms]
    [(tensorRight ((pull gB Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c'.fbar Λ).obj ((pull gB Λ).obj L))).PreservesHomology]
    [(tensorRight ((pull c'.fbar Λ).obj ((pull gB Λ).obj L))).PreservesMonomorphisms]
    (n : ℕ) (F : EtSh Λ X) :
    pullTensMap Λ gB (((push c.fbar Λ).rightDerived n).obj ((c.ext Λ).obj F)) L ≫
      (q.bcSR n F ▷ ((pull gB Λ).obj L)) ≫
      projMorR c' gP' ((pull gB Λ).obj L) n ((pull q.gX Λ).obj F) =
    (pull gB Λ).map (projMorR c gP L n F) ≫ q.bcSR n (F ⊗ (pull f Λ).obj L) ≫
      ((c'.ext Λ) ⋙ ((push c'.fbar Λ).rightDerived n)).map (bcTensS Λ q F L) := by
  rw [projMorR_eq, projMorR_eq, bcSR_eq, bcSR_eq]
  exact kc_bcAlg (pull gB Λ)
    (projGen_natural Λ c'.fbar ((pull gB Λ).obj L) n
      (W := (pull q.gP Λ).obj ((c.ext Λ).obj F))
      (W' := (c'.ext Λ).obj ((pull q.gX Λ).obj F)) ((q.extS Λ).hom.app F))
    (projGen_bcMorSq Λ q.gP gB c.fbar c'.fbar q.hf L n ((c.ext Λ).obj F))
    (bcMorSq_natural Λ q.gP gB c.fbar c'.fbar q.hf n (kappaIso c gP F L).hom)
    (kc_pmap3 ((push c'.fbar Λ).rightDerived n) (c'.ext Λ) (kapSq_ext q gP gP' F L))

/-- **The projection morphism commutes with `bcS`** (`bcTensS` on the right). -/
theorem projMor_bcS (L : EtSh Λ B) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms]
    [(tensorRight ((pull gB Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c'.fbar Λ).obj ((pull gB Λ).obj L))).PreservesHomology]
    [(tensorRight ((pull c'.fbar Λ).obj ((pull gB Λ).obj L))).PreservesMonomorphisms]
    (n : ℕ) (F : EtSh Λ X) :
    pullTensMap Λ gB ((c.Rshriek Λ n).obj F) L ≫ ((q.bcS Λ n).app F ▷ (pull gB Λ).obj L) ≫
      projMor c' gP' ((pull gB Λ).obj L) n ((pull q.gX Λ).obj F) =
    (pull gB Λ).map (projMor c gP L n F) ≫ (q.bcS Λ n).app (F ⊗ (pull f Λ).obj L) ≫
      (c'.Rshriek Λ n).map (bcTensS Λ q F L) :=
  projMor_bcS_rd q gP gP' L n F

end CptSq

end RamanujanPetersson.EtCupA

end

end

-- ===== S4.Def_RP_EtCupA_KPIso =====
section

/-!
# S4-EtCup-A, STALK (K1d): the projection-formula isomorphism commutes with `bcS` of a `CptSq`

`projIso_bcS` / `projIso_bcS_inv`: `projMor_bcS` for `projIso` (towers, free closed stalks; `gP := c.fbar ≫ gS`,
`gP' := c'.fbar ≫ gS'`), and the same square with both `projIso`s inverted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S' : Scheme.{0}} [IsNoetherian S] [IsNoetherian S']
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]
  (gS' : S' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS']

namespace CptSq

variable {X' X : Scheme.{0}} {f' : X' ⟶ S'} {f : X ⟶ S} {c' : Cpt f'} {c : Cpt f} {gB : S' ⟶ S}
  (q : CptSq c' c gB)

include p l hl m hΛ in
/-- **`projIso` commutes with `bcS`**. -/
theorem projIso_bcS (hc : C2.IsTower K gS c.fbar) (hc' : C2.IsTower K gS' c'.fbar)
    (L : EtSh Λ S) (hL : FreeClosedStalks Λ L) (hL' : FreeClosedStalks Λ ((pull gB Λ).obj L))
    [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms]
    [(tensorRight ((pull gB Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c'.fbar Λ).obj ((pull gB Λ).obj L))).PreservesHomology]
    [(tensorRight ((pull c'.fbar Λ).obj ((pull gB Λ).obj L))).PreservesMonomorphisms]
    (n : ℕ) (F : EtSh Λ X) :
    (pullTensMap Λ gB ((c.Rshriek Λ n).obj F) L ≫ ((q.bcS Λ n).app F ▷ (pull gB Λ).obj L)) ≫
      (projIso K Λ p l hl m hΛ gS' c' hc' ((pull gB Λ).obj L) hL' n ((pull q.gX Λ).obj F)).hom =
    ((pull gB Λ).mapIso (projIso K Λ p l hl m hΛ gS c hc L hL n F)).hom ≫
      ((q.bcS Λ n).app (F ⊗ (pull f Λ).obj L) ≫ (c'.Rshriek Λ n).map (bcTensS Λ q F L)) := by
  rw [Category.assoc, Functor.mapIso_hom, projIso_hom, projIso_hom]
  exact projMor_bcS q (c.fbar ≫ gS) (c'.fbar ≫ gS') L n F

include p l hl m hΛ in
/-- **`projIso⁻¹` commutes with `bcS`**. -/
theorem projIso_bcS_inv (hc : C2.IsTower K gS c.fbar) (hc' : C2.IsTower K gS' c'.fbar)
    (L : EtSh Λ S) (hL : FreeClosedStalks Λ L) (hL' : FreeClosedStalks Λ ((pull gB Λ).obj L))
    [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms]
    [(tensorRight ((pull gB Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c'.fbar Λ).obj ((pull gB Λ).obj L))).PreservesHomology]
    [(tensorRight ((pull c'.fbar Λ).obj ((pull gB Λ).obj L))).PreservesMonomorphisms]
    (n : ℕ) (F : EtSh Λ X) :
    (pull gB Λ).map (projIso K Λ p l hl m hΛ gS c hc L hL n F).inv ≫
      pullTensMap Λ gB ((c.Rshriek Λ n).obj F) L ≫ ((q.bcS Λ n).app F ▷ (pull gB Λ).obj L) =
    (q.bcS Λ n).app (F ⊗ (pull f Λ).obj L) ≫ (c'.Rshriek Λ n).map (bcTensS Λ q F L) ≫
      (projIso K Λ p l hl m hΛ gS' c' hc' ((pull gB Λ).obj L) hL' n ((pull q.gX Λ).obj F)).inv := by
  have h := kk_inv _ _ (projIso_bcS K Λ p l hl m hΛ gS gS' q hc hc' L hL hL' n F)
  rw [Functor.mapIso_inv] at h
  simpa only [Category.assoc] using h

end CptSq

end RamanujanPetersson.EtCupA

end

end


