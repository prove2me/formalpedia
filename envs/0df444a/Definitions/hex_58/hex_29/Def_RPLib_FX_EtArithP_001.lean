-- Prove2me | Definitions.hex_58.hex_29.Def_RPLib_FX_EtArithP_001
-- name    : RPLib_FX_EtArithP_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:37:15.841977+00:00
-- url     : https://prove2.me/theorems/58297a97-64ed-5e78-9d6c-f5c10b2858cc
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 001
-- statement:
--   File 001 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
--   * `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtCompact_ChAmb`: S4-EtCompact, part 7: closed change of ambient (E0Probe P2d)
--   * `S4.Def_RP_EtArith_A_CutPush`: S4-EtArith-A, part 8 (row P15-FROB, cut transport): `i_*` commutes with cuts, naturally
--   * `S4.Def_RP_EtArith_A_SigCut`: S4-EtArith-A, part 9 (row P15-FROB): σ-transport of cuts, natural in the sheaf and the opens
--   * `S4.Def_RP_EtArith_A_SigWV`: S4-EtArith-A, part 10 (row P15-FROB): Weil structures on cuts by σ-stable opens
--   * `S4.Def_RP_EtArith_A_ArithF`: S4-EtArith-A, part 12 (row P15-FROB): `arith` on `H^n_c(S, -)`
--   * `S4.Def_RP_EtArith_A_ArithM`: S4-EtArith-A, part 15 (row P15-FROB): `HcMap` and the total cut as Weil maps
--   * `S4.Def_RP_EtArith_A_SigA1`: S4-EtArith-A, part 1 (row SIGMA): `σ` on `Spec K` and on `A^1_K`
--   * `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
--   * `S4.Def_RP_EtArith_P_H0KPt`: S4-EtArith-P, part Pa6b (row A8): stalks at a `K`-point and at its scheme point
--   * `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
--   * `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
--   * `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
--   * `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
--   * `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
--   * `S4.Def_RP_EtArith_P_H0EvC`: S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point
--   * `S4.Def_RP_EtArith_P_H0Cut`: S4-EtArith-P, part Pa6d (row A8): stalks of `cutWV W V G` at points of `W \ V` (step IV)
--   * `S4.Def_RP_EtArith_P_H0Ext`: S4-EtArith-P, part Pa6a (row P4-ARITH / A8): `H^0_c` of finitely many closed points
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--   * `S4.Def_RP_EtArith_P_H0Push`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cell of `i_*` (step IIIa)
--   * `S4.Def_RP_EtArith_P_H0Lsh`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)
--   * `S4.Def_RP_EtArith_P_H0Frob`: S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)
--   * `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_e2.hex_06.Def_RPLib_FX_EtArithA_003

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 001

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
* `S4.Def_RP_EtCompact_CutMap`: S4-EtCompact, part 4: maps between cut sheaves
* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtCompact_ChAmb`: S4-EtCompact, part 7: closed change of ambient (E0Probe P2d)
* `S4.Def_RP_EtArith_A_CutPush`: S4-EtArith-A, part 8 (row P15-FROB, cut transport): `i_*` commutes with cuts, naturally
* `S4.Def_RP_EtArith_A_SigCut`: S4-EtArith-A, part 9 (row P15-FROB): σ-transport of cuts, natural in the sheaf and the opens
* `S4.Def_RP_EtArith_A_SigWV`: S4-EtArith-A, part 10 (row P15-FROB): Weil structures on cuts by σ-stable opens
* `S4.Def_RP_EtArith_A_ArithF`: S4-EtArith-A, part 12 (row P15-FROB): `arith` on `H^n_c(S, -)`
* `S4.Def_RP_EtArith_A_ArithM`: S4-EtArith-A, part 15 (row P15-FROB): `HcMap` and the total cut as Weil maps
* `S4.Def_RP_EtArith_A_SigA1`: S4-EtArith-A, part 1 (row SIGMA): `σ` on `Spec K` and on `A^1_K`
* `S4.Def_RP_EtArith_A_PbcSig`: S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points
* `S4.Def_RP_EtArith_P_H0KPt`: S4-EtArith-P, part Pa6b (row A8): stalks at a `K`-point and at its scheme point
* `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
* `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
* `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
* `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
* `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
* `S4.Def_RP_EtArith_P_H0EvC`: S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point
* `S4.Def_RP_EtArith_P_H0Cut`: S4-EtArith-P, part Pa6d (row A8): stalks of `cutWV W V G` at points of `W \ V` (step IV)
* `S4.Def_RP_EtArith_P_H0Ext`: S4-EtArith-P, part Pa6a (row P4-ARITH / A8): `H^0_c` of finitely many closed points
* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
* `S4.Def_RP_EtArith_P_H0Push`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cell of `i_*` (step IIIa)
* `S4.Def_RP_EtArith_P_H0Lsh`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)
* `S4.Def_RP_EtArith_P_H0Frob`: S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)
* `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_CutSet =====
section

/-!
# S4-EtSheaves, part 21: `F_S` for a subset `S`

For an open `W`: `openCut W F = j_! j^* F` with `openCutι : F_W ⟶ F`. For the closed complement of an open `V`:
`quotCut V F = coker (F_V ⟶ F)` (`= i_* i^* F`, part 19). For any `S`: `cut S F = (F_{closure S})_O` with
`O = interior (coborder S)` (`= coborder S`, open, when `S` is locally closed). For `S` locally closed the stalk of
`cut S F` is `F_s` over `S` (`cutStalkIso`) and zero elsewhere (`isZero_stalk_cut`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

variable {Λ}

/-- **Stalks of `F_S` over `S`** (`S` locally closed): `(F_S)_s ≅ F_s`. -/
def cutStalkIso {S : Set X} (hS : IsLocallyClosed S) (F : EtSh Λ X) (s : GeomPt X) (hs : s.center ∈ S) :
    (s.stalkF Λ).obj (cut Λ S F) ≅ (s.stalkF Λ).obj F :=
  @asIso _ _ _ _ ((s.stalkF Λ).map (openCutι Λ (cutOpen S) (quotCut Λ (cutCompl S) F)))
      (isIso_stalk_openCutι (cutOpen S) (quotCut Λ (cutCompl S) F) s (mem_cutOpen hS hs)) ≪≫
    (@asIso _ _ _ _ ((s.stalkF Λ).map (quotCutπ Λ (cutCompl S) F))
      (isIso_stalk_quotCutπ (cutCompl S) F s (not_not.2 (subset_closure hs)))).symm

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_CutMap =====
section

/-!
# S4-EtCompact, part 4: maps between cut sheaves

For opens `W' ≤ W` the inclusion `j_{W'!} G|_{W'} ⟶ j_{W!} G|_W` (`openCutLe`, the lift of
`openCutι W'` through the monomorphism `openCutι W`), for opens `V ≤ V'` the quotient map
`G / j_{V!} ⟶ G / j_{V'!}` (`quotCutLe`), functoriality `openCutMap`, and their stalks.
`cutWV W V F := j_{W!}(F / j_{V!} F|_V)|_W` is `F` cut to `W ∩ Vᶜ`; its stalks are
`F_x` for `x ∈ W \ V` and `0` otherwise.
All identities are checked on stalks at the points `geomPtAt x`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section OpenLe

end OpenLe

section QuotLe

end QuotLe

section OpenMap

end OpenMap

/-- Stalks of `cutWV W V F` at points of `W \ V` are those of `F`. -/
def cutWVStalkIso {W V : X.Opens} (F : EtSh Λ X) (s : GeomPt X) (hW : s.center ∈ W)
    (hV : s.center ∉ V) : (s.stalkF Λ).obj (cutWV Λ W V F) ≅ (s.stalkF Λ).obj F :=
  @asIso _ _ _ _ ((s.stalkF Λ).map (openCutι Λ W (quotCut Λ V F)))
      (isIso_stalk_openCutι W _ s hW) ≪≫
    (@asIso _ _ _ _ ((s.stalkF Λ).map (quotCutπ Λ V F)) (isIso_stalk_quotCutπ V F s hV)).symm

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_H0 =====
section

/-!
# S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk

* `galRep_unitSh`: `Gal(κ(x)^sep/κ(x))` acts trivially on the stalks of `Λ_X`;
* `h0Eval G x : H⁰(X, G) →+ G_x̄`, evaluation of a global section at `1 ∈ (Λ_X)_x̄ ≅ Λ`; it lands in the
  Galois invariants (`h0Eval_mem`);
* **`h0Equiv`**: for `A` a noetherian integrally closed domain and `G` lisse on `Spec A`,
  `H⁰(Spec A, G) ≃+ (G_η̄)^{Gal(η)}`; `fibRep_invariants`: the same submodule is the `π₁`-invariants of the
  fibre representation, so `H⁰(Spec A, G) ≃+ (G_η̄)^{π₁}` (`h0EquivPi1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr

universe u

section General

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]

/-- **Evaluation at `1`**: a degree-`0` class `α ∈ H⁰(X, G) = Hom(Λ_X, G)` goes to `α_x̄(1) ∈ G_x̄`. -/
def h0Eval (G : EtSh Λ X) (x : X) : H Λ G 0 →+ stalk Λ G x where
  toFun α := (((geomPtAt x).stalkF Λ).map (Abelian.Ext.addEquiv₀ α)).hom (oneStalk Λ x)
  map_zero' := by simp only [map_zero, Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  map_add' α β := by
    simp only [map_add, Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply]

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_HcBd =====
section

/-!
# S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`

* `StkTr.isIso_residueFieldMap`: maps surjective on stalks (closed immersions) induce isomorphisms of residue fields;
  `StkTr.mapPtIso'`, **`StkTr.isZero_push_closed`**: `(i_* G)_(i t) = 0` when `G_t = 0` (`i` a closed immersion);
* `hc_genStalk`: the generic stalk of `ι_* i_* j_! F_S` vanishes when no point of `S` lies over the generic point;
* **`Cpt.hc_add_three_eq_zero_P1`**: `H^(n+3)_c(S, F) = 0` for every compactification `c` whose ambient embeds into
  `P¹` by a closed immersion, every `S` and every `F` (`dim ≤ 1`);
* **`Cpt.hc_succ_eq_zero_P1`**: `H^(n+1)_c(S, F) = 0` when no point of `S` lies over the generic point of `P¹`
  (`dim S = 0`);
* `A1.hc_add_three_eq_zero_all`: the case `A¹ ⊆ P¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

/-- A map surjective on stalks induces isomorphisms of residue fields. -/
theorem isIso_residueFieldMap [SurjectiveOnStalks i] (z : Z) : IsIso (i.residueFieldMap z) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(i.residueFieldMap z).hom.injective, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨b, rfl⟩ := i.stalkMap_surjective z a
  exact ⟨X.residue (i z) b, congrArg (fun φ : X.presheaf.stalk (i z) ⟶ Z.residueField z => φ.hom b)
    (Scheme.residue_residueFieldMap (f := i) z)⟩

theorem pt_map' (t : Z) : ((geomPtAt t).map i).pt =
    Spec.map (i.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (Z.residueField t)
      (SeparableClosure (Z.residueField t)))) ≫ X.fromSpecResidueField (i t) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (Z.residueField t) (SeparableClosure (Z.residueField t)))) ≫
    Z.fromSpecResidueField t) ≫ i = _
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
  exact congrArg (· ≫ X.fromSpecResidueField (i t)) (Spec.map_comp _ _).symm

theorem sep_map' (t : Z) [IsIso (i.residueFieldMap t)] :
    @Algebra.IsSeparable (X.residueField (i t)) (SeparableClosure (Z.residueField t)) _ _
    (i.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (Z.residueField t)
      (SeparableClosure (Z.residueField t)))).hom.toAlgebra := by
  let _ : Algebra (X.residueField (i t)) (SeparableClosure (Z.residueField t)) :=
    (i.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (Z.residueField t)
      (SeparableClosure (Z.residueField t)))).hom.toAlgebra
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := Z.residueField t) (B₁ := SeparableClosure (Z.residueField t))
    (asIso (i.residueFieldMap t)).symm.commRingCatIsoToRingEquiv (RingEquiv.refl _) ?_
  refine RingHom.ext fun r => ?_
  have e : (i.residueFieldMap t).hom ((inv (i.residueFieldMap t)).hom r) = r :=
    congrArg (fun f => f.hom r) (IsIso.inv_hom_id (i.residueFieldMap t))
  exact congrArg (algebraMap (Z.residueField t) (SeparableClosure (Z.residueField t))) e

/-- `geomPtAt t ≫ i ≅ geomPtAt (i t)` when `i` induces an isomorphism of residue fields at `t`. -/
def mapPtIso' (t : Z) [IsIso (i.residueFieldMap t)] : ((geomPtAt t).map i).point ≅ (geomPtAt (i t)).point :=
  GPtIso.ptIso (GPtIso.overIsoGeomPtAt (i t) ((geomPtAt t).map i) _ (pt_map' i t) (sep_map' i t))

variable [IsClosedImmersion i] (Λ : Type u) [CommRing Λ]

/-- **`(i_* G)_(i t) = 0` when `G_t = 0`** (`i` a closed immersion). -/
theorem isZero_push_closed (G : EtSh Λ Z) (t : Z) (h : IsZero (stalk Λ G t)) :
    IsZero (stalk Λ ((push i Λ).obj G) (i t)) := by
  have := isIso_residueFieldMap i t
  exact (h.of_iso ((pushStalkIso Λ i (geomPtAt t)).app G)).of_iso ((ptIsoSheafFiber Λ (mapPtIso' i t)).app _)

end RamanujanPetersson.EtCompact.StkTr

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_PtSec =====
section

/-!
# S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points

`Y` locally noetherian and quasi-compact, `S` a finite set of closed points with trivial `Gal`, `Q` with zero stalks
off `S`:
* `h0Pt Q S : H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` (the stalk values `α_s̄(1)`); `h0Pt_injective`;
* `sc_homEquiv`: `c(1)` over the terminal object is the adjunct of `c`; `h0Eval_ofSec`: the map attached to a global
  section `q` has stalk value the germ of `q`;
* **`h0Pt_surjective`** (sections with prescribed germs, `Cech.exists_ux_eq`), **`h0PtEquiv`**;
* on `P¹`: **`P1.h0BdEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} Q_s̄` for the boundary sheaf `Q = coker(j_! G → j_* G)` of a
  nonempty open `j : U ⟶ P¹` with finite complement `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact Cech Supp

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- The constant family `m` in the sections of the skyscraper `x̄_* M` over `T`. -/
def constFam {M : ModuleCat.{u} Λ} (ι : Type u) (m : M) : (∏ᶜ fun _ : ι => M : ModuleCat.{u} Λ) :=
  (Pi.lift fun _ : ι => ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)).hom (1 : Λ)

theorem π_constFam {M : ModuleCat.{u} Λ} (ι : Type u) (m : M) (i : ι) :
    (Pi.π (fun _ : ι => M) i).hom (constFam ι m) = m := by
  rw [constFam, ← ModuleCat.comp_apply, Pi.lift_π]
  exact one_smul Λ m

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact PtSec

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_ChAmb =====
section

/-!
# S4-EtCompact, part 7: closed change of ambient (E0Probe P2d)

For a closed immersion `i : Z ⟶ X` and opens `W, V` of `X`, cutting commutes with `i_*`:
`cutWV W V (i_* G) ≅ i_* (cutWV (i⁻¹W) (i⁻¹V) G)` (checked on the covering family of geometric
points `cutPts i`). Hence compactly supported cohomology of `i⁻¹(W ∩ Vᶜ)` may be computed in the
ambient `X`: `H^n_c(X; W, V; i_* G) ≃ H^n_c(Z; i⁻¹W, i⁻¹V; G)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Family

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} {κ : Type u} (s : κ → GeomPt X)
  (hs : ⋃ k, Set.range (s k).pt = Set.univ)

include hs

/-- Zero morphisms are detected on a covering family of geometric points. -/
theorem eq_zero_of_family {F G : EtSh Λ X} (φ : F ⟶ G) (h : ∀ k, ((s k).stalkF Λ).map φ = 0) :
    φ = 0 := by
  refine ((conservative_family s hs).jointlyFaithful (ModuleCat.{u} Λ)).map_injective ?_
  rintro ⟨Φ, hΦ⟩
  cases hΦ with
  | mk k =>
    show ((s k).stalkF Λ).map φ = ((s k).stalkF Λ).map 0
    rw [h k, Functor.map_zero]

end Family

theorem isIso_of_isZero' {C : Type*} [Category C] {A B : C} (f : A ⟶ B) (hA : IsZero A)
    (hB : IsZero B) : IsIso f :=
  ⟨⟨hB.to_ A, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

section ChAmb

variable {Λ : Type u} [CommRing Λ] {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem isIso_stalk_push_map_iff (t : GeomPt Z) {G G' : EtSh Λ Z} (φ : G ⟶ G') :
    IsIso (((t.map i).stalkF Λ).map ((push i Λ).map φ)) ↔ IsIso ((t.stalkF Λ).map φ) :=
  NatIso.isIso_map_iff (pushStalkIso Λ i t) φ

theorem isZero_stalk_push_iff (t : GeomPt Z) (G : EtSh Λ Z) :
    IsZero (((t.map i).stalkF Λ).obj ((push i Λ).obj G)) ↔ IsZero ((t.stalkF Λ).obj G) :=
  ⟨fun h => h.of_iso ((pushStalkIso Λ i t).app G).symm,
    fun h => h.of_iso ((pushStalkIso Λ i t).app G)⟩

variable (V : X.Opens) (G : EtSh Λ Z)

theorem openCutι_comp_cokernel_push :
    openCutι Λ V ((push i Λ).obj G) ≫ cokernel.π ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G)) = 0 := by
  refine eq_zero_of_family (cutPts i) (cutPts_cover i) _ (fun k => ?_)
  rw [Functor.map_comp]
  cases k with
  | inl z =>
    show (((geomPtAt z).map i).stalkF Λ).map (openCutι Λ V ((push i Λ).obj G)) ≫
      (((geomPtAt z).map i).stalkF Λ).map
        (cokernel.π ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G))) = 0
    by_cases hz : z ∈ i ⁻¹ᵁ V
    · have h1 : IsIso ((((geomPtAt z).map i).stalkF Λ).map
          ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G))) :=
        (isIso_stalk_push_map_iff i (geomPtAt z) _).2
          (isIso_stalk_openCutι (i ⁻¹ᵁ V) G _ (mem_center_geomPtAt hz))
      have h2 : (((geomPtAt z).map i).stalkF Λ).map
          (cokernel.π ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G))) = 0 := by
        rw [← IsIso.inv_hom_id_assoc ((((geomPtAt z).map i).stalkF Λ).map
          ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G))) ((((geomPtAt z).map i).stalkF Λ).map
            (cokernel.π ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G)))), ← Functor.map_comp,
          cokernel.condition, Functor.map_zero, comp_zero]
      rw [h2, comp_zero]
    · exact (isZero_stalk_openCut V _ _ (by
        rw [center_map', center_geomPtAt]; exact hz)).eq_of_src _ _
  | inr y =>
    have hy : ((cutPts i (.inr y)).center) ∉ Set.range i := by
      show ((geomPtAt y).map (complOpens i).ι).center ∉ Set.range i
      rw [center_map', center_geomPtAt]
      exact Set.disjoint_left.1 (disjoint_complOpens i) (Set.mem_range_self y)
    rw [(push_stalk_isZero_of_not_mem Λ i _ hy G).eq_of_tgt
      (((cutPts i (.inr y)).stalkF Λ).map (openCutι Λ V ((push i Λ).obj G))) 0, zero_comp]

/-- `j_! j^* (i_* G) ⟶ i_* (j'_! j'^* G)` (`j`, `j'` the inclusions of `V`, `i⁻¹V`). -/
def pushOpenCut : openCut Λ V ((push i Λ).obj G) ⟶ (push i Λ).obj (openCut Λ (i ⁻¹ᵁ V) G) :=
  Abelian.monoLift ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G)) (openCutι Λ V ((push i Λ).obj G))
    (openCutι_comp_cokernel_push i V G)

@[reassoc]
theorem pushOpenCut_comp :
    pushOpenCut i V G ≫ (push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G) = openCutι Λ V ((push i Λ).obj G) :=
  Abelian.monoLift_comp _ _ _

theorem isIso_stalk_pushOpenCut (t : GeomPt Z) (ht : t.center ∈ i ⁻¹ᵁ V) :
    IsIso (((t.map i).stalkF Λ).map (pushOpenCut i V G)) := by
  have h1 : IsIso (((t.map i).stalkF Λ).map ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G))) :=
    (isIso_stalk_push_map_iff i t _).2 (isIso_stalk_openCutι (i ⁻¹ᵁ V) G t ht)
  have h2 : IsIso (((t.map i).stalkF Λ).map (openCutι Λ V ((push i Λ).obj G))) :=
    isIso_stalk_openCutι V _ (t.map i) (by rw [center_map']; exact ht)
  have h3 : IsIso (((t.map i).stalkF Λ).map (pushOpenCut i V G) ≫
      ((t.map i).stalkF Λ).map ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G))) := by
    rw [← Functor.map_comp, pushOpenCut_comp]; exact h2
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (((t.map i).stalkF Λ).map ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ V) G))) h1 h3

end ChAmb

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtArith_A_CutPush =====
section

/-!
# S4-EtArith-A, part 8 (row P15-FROB, cut transport): `i_*` commutes with cuts, naturally

For a closed immersion `i : Z ⟶ X` (in the Frobenius setting `i = σ⁻¹` for an automorphism `σ`), the lib iso
`pushCutWVIso i V G W : cutWV W V (i_* G) ≅ i_* (cutWV (i⁻¹W) (i⁻¹V) G)` (S4-EtCompact ChAmb) is characterized by
`pushCutWVIso_hom_ι`, and is natural

* in the sheaf (`pushCutWVIso_natural`),
* in shrinking `W` (`pushCutWVIso_openCutLe`, the map `f` of the excision complex),
* in growing `V` (`pushCutWVIso_quotCutLe`, the map `g` of the excision complex).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ] {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

variable (V : X.Opens) (G : EtSh Λ Z) (W : X.Opens)

instance mono_push_openCutι (W' : Z.Opens) (Q : EtSh Λ Z) : Mono ((push i Λ).map (openCutι Λ W' Q)) :=
  inferInstance

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_SigCut =====
section

/-!
# S4-EtArith-A, part 9 (row P15-FROB): σ-transport of cuts, natural in the sheaf and the opens

For an automorphism `σ : X ≅ X` and opens `W, V`:
**`cutWVSig0 σ W V G : cutWV W V (σ^* G) ≅ σ^* (cutWV (σ⁻¹ ⁻¹ W) (σ⁻¹ ⁻¹ V) G)`**, built from `σ^* ≅ (σ⁻¹)_*` (S4-EtPBC-C1)
and `pushCutWVIso` (S4-EtCompact ChAmb). It is natural in `G` (`cutWVSig0_natural`) and commutes with the two
maps of the excision complex (`cutWVSig0_cutWVLe`, `cutWVSig0_cutWVQLe`). For σ-stable sets the opens
`cutOpen S`, `cutCompl S` are σ-stable (`preimage_cutOpen`, `preimage_cutCompl`).

Kernel note: all statements use the constants `cutWVMap`, `cutWVLe`, `cutWVQLe`, whose types are in `cutWV`
form, so the objects of every `≫` and `NatTrans.app` agree syntactically (a `NatTrans.app α (openCut ..)` vs
`NatTrans.app α (cutWV ..)` mismatch makes the kernel unfold `pullIsoPushInv`: 51 s timeouts).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

section Paste

/-- Three commuting squares paste (generic; keeps the kernel off the concrete morphisms). -/
theorem paste3 {C : Type*} [Category C] {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : C} {x₁ : A₁ ⟶ B₁} {p : A₁ ⟶ A₂}
    {p' : B₁ ⟶ B₂} {x₂ : A₂ ⟶ B₂} {q : A₂ ⟶ A₃} {q' : B₂ ⟶ B₃} {x₃ : A₃ ⟶ B₃} {r : A₃ ⟶ A₄}
    {r' : B₃ ⟶ B₄} {y : A₄ ⟶ B₄} (h1 : x₁ ≫ p' = p ≫ x₂) (h2 : x₂ ≫ q' = q ≫ x₃)
    (h3 : x₃ ≫ r' = r ≫ y) : x₁ ≫ p' ≫ q' ≫ r' = (p ≫ q ≫ r) ≫ y := by
  rw [reassoc_of% h1, reassoc_of% h2, h3]
  simp only [Category.assoc]

end Paste

section Nat

variable {X : Scheme.{u}}

theorem openCutMap_comp_map (W : X.Opens) {Q Q' Q'' : EtSh Λ X} (f : Q ⟶ Q') (g : Q' ⟶ Q'') :
    openCutMap W (f ≫ g) = openCutMap W f ≫ openCutMap W g := by
  simp only [openCutMap, Functor.map_comp]

theorem quotMap_comp_map (V : X.Opens) {G G' G'' : EtSh Λ X} (f : G ⟶ G') (g : G' ⟶ G'') :
    quotMap V (f ≫ g) = quotMap V f ≫ quotMap V g :=
  (quotFunctor Λ V).map_comp f g

theorem cutWVFunctor_map_eq (W V : X.Opens) {G G' : EtSh Λ X} (f : G ⟶ G') :
    (cutWVFunctor Λ W V).map f = openCutMap W (quotMap V f) :=
  rfl

/-- `quotCutLe` is natural in the sheaf. -/
theorem quotCutLe_natural {V V' : X.Opens} (h : V ≤ V') {G G' : EtSh Λ X} (a : G ⟶ G') :
    quotMap V a ≫ quotCutLe h G' = quotCutLe h G ≫ quotMap V' a := by
  refine coequalizer.hom_ext ?_
  change quotCutπ Λ V G ≫ _ = quotCutπ Λ V G ≫ _
  simp only [quotCutπ_comp_quotMap_assoc, quotCutπ_comp_quotCutLe, quotCutπ_comp_quotCutLe_assoc,
    quotCutπ_comp_quotMap]

end Nat

section Stable

variable {X : Scheme.{u}} (σ : X ≅ X) {S : Set X} (hS : σ.inv ⁻¹' S = S)
include hS

theorem preimage_cutOpen : σ.inv ⁻¹ᵁ cutOpen S = cutOpen S := by
  ext1
  change (Scheme.homeoOfIso σ.symm) ⁻¹' interior (coborder S) = interior (coborder S)
  rw [Homeomorph.preimage_interior]
  simp only [coborder]
  rw [Set.preimage_compl, Set.preimage_sdiff, Homeomorph.preimage_closure]
  simp only [Scheme.coe_homeoOfIso_symm, hS]

theorem preimage_cutCompl : σ.inv ⁻¹ᵁ cutCompl S = cutCompl S := by
  ext1
  change (Scheme.homeoOfIso σ.symm) ⁻¹' (closure S)ᶜ = (closure S)ᶜ
  rw [Set.preimage_compl, Homeomorph.preimage_closure]
  simp only [Scheme.coe_homeoOfIso_symm, hS]

end Stable

section CutWV

variable {X : Scheme.{u}}

/-- `cutWV W V` on morphisms, typed in `cutWV` form. -/
def cutWVMap (W V : X.Opens) {G G' : EtSh Λ X} (a : G ⟶ G') : cutWV Λ W V G ⟶ cutWV Λ W V G' :=
  openCutMap W (quotMap V a)

theorem cutWVMap_eq (W V : X.Opens) {G G' : EtSh Λ X} (a : G ⟶ G') :
    cutWVMap W V a = openCutMap W (quotMap V a) :=
  rfl

theorem cutWVMap_comp (W V : X.Opens) {G G' G'' : EtSh Λ X} (f : G ⟶ G') (g : G' ⟶ G'') :
    cutWVMap W V (f ≫ g) = cutWVMap W V f ≫ cutWVMap W V g := by
  simp only [cutWVMap, openCutMap, quotMap_comp_map, Functor.map_comp]

/-- The map `g` of the excision complex (`V ≤ V'`), typed in `cutWV` form. -/
def cutWVQLe (W : X.Opens) {V V' : X.Opens} (h : V ≤ V') (G : EtSh Λ X) : cutWV Λ W V G ⟶ cutWV Λ W V' G :=
  openCutMap W (quotCutLe h G)

theorem cutWVQLe_eq (W : X.Opens) {V V' : X.Opens} (h : V ≤ V') (G : EtSh Λ X) :
    cutWVQLe W h G = openCutMap W (quotCutLe h G) :=
  rfl

theorem cutWVQLe_natural (W : X.Opens) {V V' : X.Opens} (h : V ≤ V') {G G' : EtSh Λ X} (a : G ⟶ G') :
    cutWVQLe W h G ≫ cutWVMap W V' a = cutWVMap W V a ≫ cutWVQLe W h G' := by
  rw [cutWVQLe_eq, cutWVQLe_eq, cutWVMap_eq, cutWVMap_eq, ← openCutMap_comp_map, ← openCutMap_comp_map,
    quotCutLe_natural]

end CutWV

section PushWV

/-- `Scheme.Hom.preimage_mono`, restated so that the opens `i ⁻¹ᵁ W` have this library's (`X.Opens`) form
(Mathlib's statement elaborates them over `TopologicalSpace.Opens ↥X`). -/
theorem preLe {Z X : Scheme.{u}} (i : Z ⟶ X) {W W' : X.Opens} (h : W' ≤ W) :
    (i ⁻¹ᵁ W' : Z.Opens) ≤ (i ⁻¹ᵁ W : Z.Opens) :=
  Scheme.Hom.preimage_mono i h

end PushWV

section Sig

end Sig

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_SigWV =====
section

/-!
# S4-EtArith-A, part 10 (row P15-FROB): Weil structures on cuts by σ-stable opens

For an automorphism `σ : X ≅ X` and σ-stable opens `W, V` (`σ⁻¹ ⁻¹ W = W`, `σ⁻¹ ⁻¹ V = V`):
* `cutWVSig σ hW hV G : cutWV W V (σ^* G) ≅ σ^* (cutWV W V G)` (`cutWVSig0` followed by `cutWVCongr`), natural in
  `G` and compatible with `cutWVLe`, `cutWVQLe`;
* **`cutWVW hW hV A`**: the Weil sheaf `cutWV W V A` of a Weil sheaf `A` on `(X, σ)`;
* the Weil maps `cutWVMapW` (functoriality), `cutWVLeW`, `cutWVQLeW` (the maps `f`, `g` of the excision complex).

Kernel note: the hypotheses carry type ascriptions `(σ.inv ⁻¹ᵁ W : X.Opens)`, so that the opens have the
`X.Opens` form used by `cutWVSig0` (see `preLe`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

section Gen

/-- Two commuting squares paste. -/
theorem paste2 {C : Type*} [Category C] {A₁ A₂ A₃ B₁ B₂ B₃ : C} {x₁ : A₁ ⟶ B₁} {p : A₁ ⟶ A₂}
    {p' : B₁ ⟶ B₂} {x₂ : A₂ ⟶ B₂} {q : A₂ ⟶ A₃} {q' : B₂ ⟶ B₃} {y : A₃ ⟶ B₃}
    (h1 : x₁ ≫ p' = p ≫ x₂) (h2 : x₂ ≫ q' = q ≫ y) : x₁ ≫ p' ≫ q' = (p ≫ q) ≫ y := by
  rw [reassoc_of% h1, h2, Category.assoc]

/-- A functor maps a commuting square to a commuting square. -/
theorem map_sq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B A' B' : C} {a : A ⟶ B}
    {b : B ⟶ B'} {c : A ⟶ A'} {e : A' ⟶ B'} (h : a ≫ b = c ≫ e) : F.map a ≫ F.map b = F.map c ≫ F.map e := by
  rw [← F.map_comp, h, F.map_comp]

end Gen

section Congr

variable {X : Scheme.{u}}

theorem cutWVMap_id (W V : X.Opens) (G : EtSh Λ X) : cutWVMap W V (𝟙 G) = 𝟙 (cutWV Λ W V G) :=
  (cutWVFunctor Λ W V).map_id G

/-- `cutWV W V` on isos, typed in `cutWV` form. -/
def cutWVMapIso (W V : X.Opens) {G G' : EtSh Λ X} (e : G ≅ G') : cutWV Λ W V G ≅ cutWV Λ W V G' where
  hom := cutWVMap W V e.hom
  inv := cutWVMap W V e.inv
  hom_inv_id := by rw [← cutWVMap_comp, e.hom_inv_id, cutWVMap_id]
  inv_hom_id := by rw [← cutWVMap_comp, e.inv_hom_id, cutWVMap_id]

theorem cutWVMapIso_hom (W V : X.Opens) {G G' : EtSh Λ X} (e : G ≅ G') :
    (cutWVMapIso W V e).hom = cutWVMap W V e.hom :=
  rfl

theorem cutWVMapIso_inv (W V : X.Opens) {G G' : EtSh Λ X} (e : G ≅ G') :
    (cutWVMapIso W V e).inv = cutWVMap W V e.inv :=
  rfl

/-- `cutWV` along equal opens (an `eqToIso`, typed in `cutWV` form). -/
def cutWVCongr {W₁ W₂ V₁ V₂ : X.Opens} (hW : W₁ = W₂) (hV : V₁ = V₂) (G : EtSh Λ X) :
    cutWV Λ W₁ V₁ G ≅ cutWV Λ W₂ V₂ G :=
  eqToIso (by rw [hW, hV])

theorem cutWVCongr_cutWVQLe {W₁ W₂ V₁ V₂ V₁' V₂' : X.Opens} (hW : W₁ = W₂) (hV : V₁ = V₂) (hV' : V₁' = V₂')
    (h₁ : V₁ ≤ V₁') (h₂ : V₂ ≤ V₂') (G : EtSh Λ X) :
    cutWVQLe W₁ h₁ G ≫ (cutWVCongr hW hV' G).hom = (cutWVCongr hW hV G).hom ≫ cutWVQLe W₂ h₂ G := by
  subst hW hV hV'
  simp only [cutWVCongr, eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

end Congr

section Stable

end Stable

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArithF =====
section

/-!
# S4-EtArith-A, part 12 (row P15-FROB): `arith` on `H^n_c(S, -)`

For a self-`CptIso` `d : CptIso c c` and a Weil sheaf `A` on `(X, d.eX)`:
* `frobE := arithE⁻¹`, natural in Weil maps;
* **`cutWVIsoW`**: presentation independence `cutWVIso` as a Weil map between σ-stable presentations;
* **`arithHE d hS A n`** on `H^n_c(S, A)` for a σ-stable `S` (`arithE` of the Weil sheaf `cut S A`);
  `heEquiv_arithHE`: every σ-stable presentation `S = W ∩ Vᶜ` carries it to `arithE` of `cutWV W V A`;
* σ-stability of `S ∩ O`, `S \ O` and of the excision presentations; the excision maps as Weil maps
  (`excF`, `excG`). Excision compatibility: parts 13 (`ArithX`) and 14 (`ArithBd`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section Frob

end Frob

section Pres

end Pres

section HE

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

theorem preimage_cutOpen' {S : Set X} (hS : d.eX.inv ⁻¹' S = S) :
    (d.eX.inv ⁻¹ᵁ cutOpen S : X.Opens) = cutOpen S :=
  preimage_cutOpen d.eX hS

theorem preimage_cutCompl' {S : Set X} (hS : d.eX.inv ⁻¹' S = S) :
    (d.eX.inv ⁻¹ᵁ cutCompl S : X.Opens) = cutCompl S :=
  preimage_cutCompl d.eX hS

end HE

section Exc

end Exc

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_ArithM =====
section

/-!
# S4-EtArith-A, part 15 (row P15-FROB): `HcMap` and the total cut as Weil maps

* **`hcMapS c S a n`**: the map `H^n_c(S, F) → H^n_c(S, G)` of a sheaf map `a : F ⟶ G` (E0Probe `HcMap`);
  **`hcMapS_arithHE`**: it commutes with `arithHE` for a Weil map `a` and a σ-stable `S` (P15, `HcMap` clause).
* **`cutTotal W V hV G : cutWV W V G ⟶ G`** for `V = ∅` (`openCutι` followed by `quotCutπ⁻¹`), natural in `G`,
  compatible with `cutWVCongr`, `pushCutWVIso` and `cutWVSig`; **`cutTotalW`**: it is a Weil map
  `cutWVW W V B ⟶ B` (σ-stable `W`, `V`). Used in part 16 (`ArithU`, P2(c)).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

section HcMapS

end HcMapS

section Total

variable {X : Scheme.{u}}

/-- The total cut `cutWV W V G ⟶ G` for `V = ∅`: `openCutι`, then `quotCutπ⁻¹`. -/
def cutTotal (W V : X.Opens) (hV : ∀ x : X, x ∉ V) (G : EtSh Λ X) : cutWV Λ W V G ⟶ G :=
  haveI := isIso_quotCutπ_of_forall V G hV
  openCutι Λ W (quotCut Λ V G) ≫ inv (quotCutπ Λ V G)

@[reassoc]
theorem cutTotal_π (W V : X.Opens) (hV : ∀ x : X, x ∉ V) (G : EtSh Λ X) :
    cutTotal W V hV G ≫ quotCutπ Λ V G = openCutι Λ W (quotCut Λ V G) := by
  have := isIso_quotCutπ_of_forall V G hV
  simp only [cutTotal, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem cutTotal_natural (W V : X.Opens) (hV : ∀ x : X, x ∉ V) {G G' : EtSh Λ X} (a : G ⟶ G') :
    cutWVMap W V a ≫ cutTotal W V hV G' = cutTotal W V hV G ≫ a := by
  have := isIso_quotCutπ_of_forall V G' hV
  have : Mono (quotCutπ Λ V G') := IsIso.mono_of_iso _
  rw [← cancel_mono (quotCutπ Λ V G'), Category.assoc, Category.assoc, cutTotal_π,
    ← quotCutπ_comp_quotMap, cutTotal_π_assoc, cutWVMap_eq, openCutMap_comp]

theorem cutTotal_congr {W₁ W₂ V₁ V₂ : X.Opens} (hW : W₁ = W₂) (hV : V₁ = V₂) (h₁ : ∀ x : X, x ∉ V₁)
    (h₂ : ∀ x : X, x ∉ V₂) (G : EtSh Λ X) :
    (cutWVCongr hW hV G).hom ≫ cutTotal W₂ V₂ h₂ G = cutTotal W₁ V₁ h₁ G := by
  subst hW hV
  simp only [cutWVCongr, eqToIso_refl, Iso.refl_hom, Category.id_comp]

end Total

section Univ

end Univ

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_SigA1 =====
section

/-!
# S4-EtArith-A, part 1 (row SIGMA): `σ` on `Spec K` and on `A^1_K`

For a ring automorphism `τ` of `K` (in the application the `q`-power Frobenius `frobK`, an automorphism
when `K` is perfect, e.g. algebraic over `F_q` and algebraically closed):
* `specAut τ : Spec R ≅ Spec R`, with `hom = Spec.map τ`;
* `sigK τ` on `Spec K` and `sigA1 τ` on `A^1_K = Spec K[t]` (coefficientwise `τ`);
* `sigA1_toSpecK`: `σ_{A^1}` covers `σ_K`: `σ_{A^1} ≫ π = π ≫ σ_K`.
No base-change presentation is used: `σ` is built directly on the lib model `A1 K`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtCompact

universe u

/-- `Spec` of a ring automorphism, as a scheme automorphism (`hom = Spec.map τ`). -/
def specAut {R : Type u} [CommRing R] (τ : R ≃+* R) :
    Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of R) :=
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso τ).op

theorem specAut_hom {R : Type u} [CommRing R] (τ : R ≃+* R) :
    (specAut τ).hom = Spec.map (CommRingCat.ofHom (τ : R →+* R)) := rfl

theorem specAut_inv {R : Type u} [CommRing R] (τ : R ≃+* R) :
    (specAut τ).inv = Spec.map (CommRingCat.ofHom (τ.symm : R →+* R)) := rfl

variable {K : Type u} [Field K] (τ : K ≃+* K)

/-- **`σ_K := Spec τ` on `Spec K`.** -/
abbrev sigK : Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of K) := specAut τ

section Frob

end Frob

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_A_PbcSig =====
section

/-!
# S4-EtArith-A, row TRANSPORT (pbcEquiv, ORCH NOTE (c) form): `pbcEquiv` under a σ-moved pair of `K`-points

For `f : P ⟶ Y`, σ-structures `σP`, `σY` with `f ≫ σY = σP ≫ f`, and two independent `K`-points `s, s'` of `Y`
with `s' ≫ σY = σ_K(τ) ≫ s` (`τ : K ≃+* K` arbitrary; no `s' = s`):

* `kPt s : GeomPt Y` (a `K`-point as a geometric point, `K` separably closed);
* **`sigSqMor`**: the morphism of `(f, s)`-squares `(f, s') ⟶ (f, s)` (`eP = σP`, `eS = σY`, `σ = σ_K(τ)`);
* **`pbcEquiv_sig`**: `pbcEquiv` at `s'` of the transported stalk element = `fibH` of `pbcEquiv` at `s`
  (S4-EtPBC-C1 `pbcEquiv_sqTr`);
* **`pbcEquiv_frob`**: for a Weil sheaf `W` on `(P, σP)`, the Frobenius form: after `R^q f_*(φ)`,
  `pbcEquiv` at `s'` = `(ι_{s'}^* φ)_* ∘ fibH ∘ pbcEquiv` at `s`.
The fibre `CptIso` for the compact form is `cptIsoBC` (Def_RP_EtArith_A_CptSig).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

section KPt

variable {K : Type u} [Field K] [IsSepClosed K] {Y : Scheme.{u}}

/-- **A `K`-point as a geometric point** (`K` separably closed). -/
def kPt (s : Spec (CommRingCat.of K) ⟶ Y) : GeomPt Y where
  Ω := K
  pt := s

theorem kPt_pt (s : Spec (CommRingCat.of K) ⟶ Y) : (kPt s).pt = s := rfl

end KPt

section Sig

variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {P Y : Scheme.{u}} {f : P ⟶ Y}
  (σP : P ≅ P) (σY : Y ≅ Y) (hf : f ≫ σY.hom = σP.hom ≫ f)
  (s s' : Spec (CommRingCat.of K) ⟶ Y) (hs : s' ≫ σY.hom = (sigK τ).hom ≫ s)

/-- **The σ-morphism of `(f, s)`-squares** `(f, s') ⟶ (f, s)`: `eP = σP`, `eS = σY`, `σ = σ_K(τ)`. -/
def sigSqMor : SqMor f f (kPt s) (kPt s') where
  eP := σP.hom
  eS := σY.hom
  wE := hf
  σ := (sigK τ).hom
  wσ := hs

end Sig

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtArith_P_H0KPt =====
section

/-!
# S4-EtArith-P, part Pa6b (row A8): stalks at a `K`-point and at its scheme point

For `K` separably closed and a `K`-point `s : Spec K ⟶ Y` with point `ptCtr s` and residue field embedding
`ptRes s : κ(ptCtr s) ⟶ K` (`SpecToEquivOfField`), when `K` is separable over `κ(ptCtr s)` (`PtSep s`; e.g. `s` a
section of a `K`-scheme, `ptSep_of_bijective`):

* `kPtIso s hs : (kPt s).point ≅ (geomPtAt (ptCtr s)).point` (`overIsoGeomPtAt`);
* **`kPtStalkIso`**: `F_(ptCtr s) ≅ F_(kPt s)`, natural in `F`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {K : Type u} [Field K] [IsSepClosed K] {Y : Scheme.{u}}

/-- The point of `Y` under the `K`-point `s`. -/
abbrev ptCtr (s : Spec (CommRingCat.of K) ⟶ Y) : Y := (Scheme.SpecToEquivOfField K Y s).1

/-- The residue field embedding `κ(ptCtr s) ⟶ K` of `s`. -/
abbrev ptRes (s : Spec (CommRingCat.of K) ⟶ Y) : Y.residueField (ptCtr s) ⟶ CommRingCat.of K :=
  (Scheme.SpecToEquivOfField K Y s).2

theorem ptRes_spec (s : Spec (CommRingCat.of K) ⟶ Y) :
    (kPt s).pt = Spec.map (ptRes s) ≫ Y.fromSpecResidueField (ptCtr s) :=
  ((Scheme.SpecToEquivOfField K Y).left_inv s).symm

/-- `K` is separable over `κ(ptCtr s)` through `ptRes s`. -/
abbrev PtSep (s : Spec (CommRingCat.of K) ⟶ Y) : Prop :=
  @Algebra.IsSeparable (Y.residueField (ptCtr s)) K _ _ (ptRes s).hom.toAlgebra

/-- **`kPt s ≅ geomPtAt (ptCtr s)`** as points of the small etale site. -/
def kPtIso (s : Spec (CommRingCat.of K) ⟶ Y) (hs : PtSep s) : (kPt s).point ≅ (geomPtAt (ptCtr s)).point :=
  GPtIso.ptIso (GPtIso.overIsoGeomPtAt (ptCtr s) (kPt s) (ptRes s) (ptRes_spec s) hs)

variable (Λ : Type u) [CommRing Λ]

/-- **`F_(ptCtr s) ≅ F_(kPt s)`**, natural in `F`. -/
def kPtStalkIso (s : Spec (CommRingCat.of K) ⟶ Y) (hs : PtSep s) :
    (geomPtAt (ptCtr s)).stalkF Λ ≅ (kPt s).stalkF Λ :=
  ptIsoSheafFiber Λ (kPtIso s hs)

end RamanujanPetersson.EtArithP

end

end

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

end Chase

section Cat

end Cat

universe v₁ v₂ v₃ v₄ v₅ v₆

variable {Λ : Type u} [CommRing Λ]

/-- **Pre-checked `AddCommGroup` on `H^n`** (high priority): `≃+`/`→+` types between `H`'s then carry this constant
instead of the raw `Ext.instAddCommGroup` term over the abelian structure of `EtSh Λ X`, whose kernel check cost
~2.5 s per scheme variable in every declaration (kb kernel_tax_raw_hasext; Ewa 5.2 s -> < 0.2 s). -/
instance (priority := high) acgH {X : Scheme.{u}} (F : EtSh Λ X) (n : ℕ) : AddCommGroup (H Λ F n) :=
  inferInstance

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Ev =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points

* `ptSep_of_section`: a section `s` of a `K`-scheme `g : Y ⟶ Spec K` is a separable `K`-point (`PtSep s`);
* `oneG t`: `1` in the stalk of `Λ_Y` at a geometric point `t` (`oneG_germ`, `oneG_germ'`: the germ of the constant
  section);
* **`evG G t : H^0(Y, G) →+ G_t`**, `α ↦ α_t(1)` (`h0Eval_eq_evG`: `h0Eval` is `evG` at `geomPtAt`); `evG_mk₀`.
Continued in `Def_RP_EtArith_P_H0EvB` (transport) and `Def_RP_EtArith_P_H0EvC` (`arithE`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Sec

end Sec

section Ev

variable (Λ : Type u) [CommRing Λ]

/-- **`1` in the stalk of `Λ_Y`** at a geometric point. -/
def oneG {Y : Scheme.{u}} (t : GeomPt Y) : (t.stalkF Λ).obj (unitSh Λ Y) :=
  (constStalkIso Λ t (ModuleCat.of Λ Λ)).inv.hom (1 : Λ)

theorem oneG_germ {Y : Scheme.{u}} (t : GeomPt Y) (V : Y.Etale) (a : t.point.fiber.obj V) :
    (t.point.toPresheafFiber V a (unitSh Λ Y).obj).hom ((constUnit (ModuleCat.of Λ Λ) V).hom 1) =
      oneG Λ t := by
  have h := congrArg (fun φ => φ.hom (1 : Λ)) (constUnit_germ t (ModuleCat.of Λ Λ) V a)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

theorem oneG_germ' {Y : Scheme.{u}} (t : GeomPt Y) (a : t.point.fiber.obj (etId Y)) :
    (t.point.toPresheafFiber (etId Y) a (unitSh Λ Y).obj).hom (oneSec Λ Y) = oneG Λ t :=
  oneG_germ Λ t (etId Y) a

end Ev

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_Pt =====
section

/-!
# S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`

For a scheme `Y` with an automorphism `σ : Y ≅ Y` covering an automorphism `e` of `Spec K` (in the application
`e = sigK τ`, `τ` the `q`-power Frobenius of `K`), a `K`-point `s : Spec K ⟶ Y` is moved to
`movePt e σ s := e.hom ≫ s ≫ σ.inv`, the unique `s'` with `s' ≫ σ.hom = e.hom ≫ s` (the relation of
`EtArithA.sigSqMor`). Then:

* `movePt` is a bijection (`movePtEquiv`) and preserves sections of a structure map `g` that `σ` covers;
* its iterates are the moved points for the powers: `(movePt e σ)^[r] = movePt (sigPow e r) (sigPow σ r)`;
* `IsPtOver e σ r s` (`s` is a point over `F_(q^r)`): `s` is fixed by the `r`-th iterate, i.e.
  `s ≫ (σ^r).hom = (e^r).hom ≫ s`;
* `ptDeg e σ s`: the minimal period, the degree of the closed point through `s`; a closed point of degree `d`
  is the orbit `orbitPt e σ s i` (`i < d`) of a point of minimal period `d`, with `d` distinct points, and `s`
  lies over `F_(q^r)` iff `ptDeg ∣ r`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithP

universe u

section Pow

end Pow

variable {K : Type u} [Field K] {Y : Scheme.{u}}

section Move

variable (e : Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of K)) (σ : Y ≅ Y)

/-- **The `σ`-moved `K`-point** `movePt e σ s := e.hom ≫ s ≫ σ.inv`. -/
def movePt (s : Spec (CommRingCat.of K) ⟶ Y) : Spec (CommRingCat.of K) ⟶ Y :=
  e.hom ≫ s ≫ σ.inv

theorem movePt_sq (s : Spec (CommRingCat.of K) ⟶ Y) : movePt e σ s ≫ σ.hom = e.hom ≫ s := by
  simp [movePt]

end Move

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_StkFrob =====
section

/-!
# S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point

For a Weil sheaf `W = (G, φ : σ^* G ≅ G)` on `(Y, σ)` (`σ` covering `σ_K(τ)`) and a `K`-point `s`:

* `stalkTr_natural`: `SqMor.stalkTr` is natural in the sheaf;
* `mvSq τ σ s`: the morphism of `(𝟙_Y, ·)`-squares moving `s` to `movePt s` (`EtArithA.sigSqMor`);
* **`stkT W s : W_s ⟶ W_(movePt s)`**: stalk transport along `σ`, then `φ` (an isomorphism, natural in `W`);
* **`orbT W i s : W_s ⟶ W_(orbitPt s i)`**: the composite of the `stkT` along the orbit;
* **`arithPt W r s h : W_s ⟶ W_s`** for `s` over `F_(q^r)` (`h : IsPtOver r s`): the `r`-th iterate through
  `φ`, the arithmetic Frobenius of the closed point through `s` when `r = ptDeg s` (its inverse **`frobPt`** is the
  geometric one), with `Λ`-linear forms `arithPtL` / `frobPtL`;
* **`stkT_arithPt`**: moving `s` along the orbit conjugates `arithPt` (so its characteristic polynomial is that
  of the closed point, independent of the `K`-point chosen over it).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA

universe u

section Nat

variable {Λ : Type u} [CommRing Λ]
variable {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁} {s₂ : GeomPt S₂}
  (m : SqMor g₁ g₂ s₁ s₂)

/-- **`stalkTr` is natural in the sheaf.** -/
theorem stalkTr_natural {G G' : EtSh Λ S₁} (a : G ⟶ G') :
    m.stalkTr G ≫ (s₂.stalkF Λ).map ((pull m.eS Λ).map a) = (s₁.stalkF Λ).map a ≫ m.stalkTr G' := by
  unfold SqMor.stalkTr isoInvN
  have h1 := (pullStalkIso m.eS Λ s₂).inv.naturality a
  have h2 := (stalkMor s₁ (s₂.map m.eS) m.σ m.wσ.symm Λ).naturality a
  simp only [Functor.comp_map] at h1
  rw [Category.assoc, ← h1, ← Category.assoc, ← h2, Category.assoc]

end Nat

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K)
  {Y : Scheme.{u}} (σ : Y ≅ Y)

/-- **The square moving `s` to `movePt s`** (`EtArithA.sigSqMor` with `f = 𝟙_Y`). -/
abbrev mvSq (s : Spec (CommRingCat.of K) ⟶ Y) :
    SqMor (𝟙 Y) (𝟙 Y) (kPt s) (kPt (movePt (sigK τ) σ s)) :=
  sigSqMor (f := 𝟙 Y) τ σ σ (by simp) s (movePt (sigK τ) σ s) (movePt_sq _ σ s)

variable (W : WeilSh Λ σ)

/-- **The Weil stalk transport** `W_s ⟶ W_(movePt s)`: `stalkTr` along `σ`, then `φ`. -/
def stkT (s : Spec (CommRingCat.of K) ⟶ Y) :
    ((kPt s).stalkF Λ).obj W.G ⟶ ((kPt (movePt (sigK τ) σ s)).stalkF Λ).obj W.G :=
  (mvSq τ σ s).stalkTr W.G ≫ ((kPt (movePt (sigK τ) σ s)).stalkF Λ).map W.φ.hom

end RamanujanPetersson.EtArithP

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

/-- A morphism of points sends `1` to `1`. -/
theorem ptHom_oneG {Y : Scheme.{u}} {s t : GeomPt Y} (e : s.point ⟶ t.point) :
    ((e.sheafFiber (A := ModuleCat.{u} Λ)).app (unitSh Λ Y)).hom (oneG Λ t) = oneG Λ s := by
  rw [← oneG_germ Λ t (etId Y) t.top, ← oneG_germ Λ s (etId Y) (e.hom.app (etId Y) t.top)]
  have h : t.point.toPresheafFiber (etId Y) t.top (unitSh Λ Y).obj ≫
      (e.presheafFiber (A := ModuleCat.{u} Λ)).app (unitSh Λ Y).obj =
      s.point.toPresheafFiber (etId Y) (e.hom.app (etId Y) t.top) (unitSh Λ Y).obj := by
    rw [GrothendieckTopology.Point.Hom.presheafFiber_app]
    exact GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _
  have h2 := congrArg (fun φ => φ.hom ((constUnit (ModuleCat.of Λ Λ) (etId Y)).hom 1)) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2

theorem iso_inv_hom_apply {C : Type*} [Category C] {F G : C ⥤ ModuleCat.{u} Λ} (e : F ≅ G) (X : C)
    (y : F.obj X) : (e.inv.app X).hom ((e.hom.app X).hom y) = y := by
  change (e.hom.app X ≫ e.inv.app X).hom y = y
  rw [Iso.hom_inv_id_app]
  rfl

/-- **`pullUnit` and the stalk transport agree on `1`.** -/
theorem pullUnit_oneG {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁}
    {s₂ : GeomPt S₂} (m : SqMor g₁ g₂ s₁ s₂) :
    ((s₂.stalkF Λ).map (pullUnit Λ m.eS).hom).hom (oneG Λ s₂) =
      (m.stalkTr (unitSh Λ S₁)).hom (oneG Λ s₁) := by
  have n1 := congrArg (fun φ => φ.hom (oneSec Λ S₂))
    (GrothendieckTopology.Point.toPresheafFiber_naturality (Φ := s₂.point) (pullUnit Λ m.eS).hom.hom
      (etId S₂) s₂.top)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n1
  rw [pullUnit_one (Λ := Λ) m.eS] at n1
  have n2 := congrArg (fun φ => φ.hom (pbSec m.eS (oneSec Λ S₁)))
    (GrothendieckTopology.Point.toPresheafFiber_w (Φ := s₂.point) (etIdPull m.eS).hom s₂.top
      ((pull m.eS Λ).obj (unitSh Λ S₁)).obj)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n2
  have hP := pullStalkIso_germ (f := m.eS) (s := s₂) (Λ := Λ) (unitSh Λ S₁) (etId S₁)
    (s₂.point.fiber.map (etIdPull m.eS).hom s₂.top) (oneSec Λ S₁)
  have e1 : (fiberMapIso m.eS s₂).inv.app (etId S₁) (s₂.point.fiber.map (etIdPull m.eS).hom s₂.top) =
      (s₂.map m.eS).top := GeomPt.eq_top _ _
  rw [e1] at hP
  have hI := (iso_inv_hom_apply Λ (pullStalkIso m.eS Λ s₂) (unitSh Λ S₁) _).symm.trans
    (congrArg (fun y => ((pullStalkIso m.eS Λ s₂).inv.app (unitSh Λ S₁)).hom y) hP)
  have hM := stalkMor_germ (s := s₁) (t := s₂.map m.eS) (σ := m.σ) (hσ := m.wσ.symm) (Λ := Λ)
    (unitSh Λ S₁) (etId S₁) s₁.top (oneSec Λ S₁)
  have e2 : (ptMor s₁ (s₂.map m.eS) m.σ m.wσ.symm).hom.app (etId S₁) s₁.top = (s₂.map m.eS).top :=
    GeomPt.eq_top _ _
  rw [e2] at hM
  rw [← oneG_germ' Λ s₂ s₂.top, ← oneG_germ' Λ s₁ s₁.top]
  refine n1.trans (n2.trans (hI.trans ?_))
  rw [← hM]
  rfl

end Ev

end RamanujanPetersson.EtArithP

end

end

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

-- ===== S4.Def_RP_EtArith_P_H0Cut =====
section

/-!
# S4-EtArith-P, part Pa6d (row A8): stalks of `cutWV W V G` at points of `W \ V` (step IV)

At a geometric point `t` with centre in `W` and not in `V`:
* `cutQIso`: the stalk of `cutWVQLe W ⊥ ≤ V : cutWV W ⊥ G ⟶ cutWV W V G` (an iso);
* `cutTIso`: the stalk of `cutTotal W ⊥ : cutWV W ⊥ G ⟶ G` (an iso);
* **`cutStk t G : (cutWV W V G)_t ≅ G_t`** := `cutQIso⁻¹ ≪≫ cutTIso`;
* **`cutStk_natural`** (in `G`, through `cutWVMap`) and **`stalkTr_cutWVSig`**: for σ-stable `W`, `V` and a square
  `m` over `σ`, `stalkTr ≫ stalk(cutWVSig⁻¹) ≫ cutStk = cutStk ≫ stalkTr`.
Proofs: generic category lemmas (`cutSig_gen`, `cutNat_gen`) instantiated with `stalkTr_natural`,
`cutWVSig_cutWVQLe`, `cutWVSig_cutTotal`, `cutWVQLe_natural`, `cutTotal_natural`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA

universe u

section Gen

universe v₁ u₁

theorem cutSig_gen {𝒞 : Type u₁} [Category.{v₁} 𝒞] {A0 A B C0 C D E0 E : 𝒞}
    (q1 : A0 ⟶ A) (qi1 : A ⟶ A0) (hq1 : qi1 ≫ q1 = 𝟙 _) (T1 : A0 ⟶ B) (StV : A ⟶ C) (St0 : A0 ⟶ C0)
    (StG : B ⟶ D) (σQ : C0 ⟶ C) (σT : C0 ⟶ D) (q' : E0 ⟶ E) (q'i : E ⟶ E0) (hq' : q' ≫ q'i = 𝟙 _)
    (T' : E0 ⟶ D) (sV : E ⟶ C) (sVi : C ⟶ E) (hsV : sV ≫ sVi = 𝟙 _) (s0 : E0 ⟶ C0) (s0i : C0 ⟶ E0)
    (hs0 : s0i ≫ s0 = 𝟙 _) (nQ : St0 ≫ σQ = q1 ≫ StV) (nT : St0 ≫ σT = T1 ≫ StG) (rQ : q' ≫ sV = s0 ≫ σQ)
    (rT : s0 ≫ σT = T') : StV ≫ sVi ≫ q'i ≫ T' = (qi1 ≫ T1) ≫ StG := by
  have e1 : StV = qi1 ≫ St0 ≫ σQ := by rw [nQ, reassoc_of% hq1]
  have e2 : σQ = s0i ≫ q' ≫ sV := by rw [rQ, reassoc_of% hs0]
  rw [e1, e2]
  simp only [Category.assoc]
  rw [← nT, ← rT]
  simp only [reassoc_of% hsV, reassoc_of% hq', reassoc_of% hs0]

theorem cutNat_gen {𝒞 : Type u₁} [Category.{v₁} 𝒞] {A0 A B A0' A' B' : 𝒞} (q : A0 ⟶ A) (qi : A ⟶ A0)
    (hq : qi ≫ q = 𝟙 _) (T : A0 ⟶ B) (q₂ : A0' ⟶ A') (qi₂ : A' ⟶ A0') (hq₂ : q₂ ≫ qi₂ = 𝟙 _) (T₂ : A0' ⟶ B')
    (mV : A ⟶ A') (m0 : A0 ⟶ A0') (a : B ⟶ B') (nQ : q ≫ mV = m0 ≫ q₂) (nT : m0 ≫ T₂ = T ≫ a) :
    mV ≫ qi₂ ≫ T₂ = (qi ≫ T) ≫ a := by
  have e : mV ≫ qi₂ = qi ≫ m0 := by
    rw [← Category.id_comp (mV ≫ qi₂), ← hq, Category.assoc, reassoc_of% nQ, hq₂, Category.comp_id]
  rw [reassoc_of% e, nT, Category.assoc]

end Gen

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

theorem not_mem_bot_opens (x : X) : x ∉ (⊥ : X.Opens) := fun hx => hx

/-- The stalk of `cutWVQLe W (⊥ ≤ V)` at a point of `W \ V`. -/
def cutQIso (W V : X.Opens) (t : GeomPt X) (ht : t.center ∈ W) (hv : t.center ∉ V) (G : EtSh Λ X) :
    (t.stalkF Λ).obj (cutWV Λ W ⊥ G) ≅ (t.stalkF Λ).obj (cutWV Λ W V G) :=
  haveI : IsIso ((t.stalkF Λ).map (quotCutLe (bot_le : (⊥ : X.Opens) ≤ V) G)) :=
    isIso_stalk_quotCutLe bot_le G t hv
  haveI : IsIso ((t.stalkF Λ).map (cutWVQLe W (bot_le : (⊥ : X.Opens) ≤ V) G)) := by
    rw [cutWVQLe_eq]
    exact isIso_stalk_openCutMap W _ t ht inferInstance
  asIso ((t.stalkF Λ).map (cutWVQLe W (bot_le : (⊥ : X.Opens) ≤ V) G))

theorem cutQIso_hom (W V : X.Opens) (t : GeomPt X) (ht : t.center ∈ W) (hv : t.center ∉ V) (G : EtSh Λ X) :
    (cutQIso W V t ht hv G).hom = (t.stalkF Λ).map (cutWVQLe W (bot_le : (⊥ : X.Opens) ≤ V) G) :=
  rfl

/-- The stalk of `cutTotal W ⊥ : cutWV W ⊥ G ⟶ G` at a point of `W`. -/
def cutTIso (W : X.Opens) (t : GeomPt X) (ht : t.center ∈ W) (G : EtSh Λ X) :
    (t.stalkF Λ).obj (cutWV Λ W ⊥ G) ≅ (t.stalkF Λ).obj G :=
  haveI : IsIso ((t.stalkF Λ).map (quotCutπ Λ ⊥ G)) := isIso_stalk_quotCutπ ⊥ G t (not_mem_bot_opens _)
  haveI : IsIso ((t.stalkF Λ).map (openCutι Λ W (quotCut Λ ⊥ G))) := isIso_stalk_openCutι W _ t ht
  haveI : IsIso ((t.stalkF Λ).map (cutTotal W ⊥ not_mem_bot_opens G) ≫ (t.stalkF Λ).map (quotCutπ Λ ⊥ G)) := by
    rw [← Functor.map_comp, cutTotal_π]
    infer_instance
  haveI : IsIso ((t.stalkF Λ).map (cutTotal W ⊥ not_mem_bot_opens G)) :=
    IsIso.of_isIso_comp_right _ ((t.stalkF Λ).map (quotCutπ Λ ⊥ G))
  asIso ((t.stalkF Λ).map (cutTotal W ⊥ not_mem_bot_opens G))

theorem cutTIso_hom (W : X.Opens) (t : GeomPt X) (ht : t.center ∈ W) (G : EtSh Λ X) :
    (cutTIso W t ht G).hom = (t.stalkF Λ).map (cutTotal W ⊥ not_mem_bot_opens G) :=
  rfl

/-- **The stalk of `cutWV W V G` at a point of `W \ V` is the stalk of `G`.** -/
def cutStk (W V : X.Opens) (t : GeomPt X) (ht : t.center ∈ W) (hv : t.center ∉ V) (G : EtSh Λ X) :
    (t.stalkF Λ).obj (cutWV Λ W V G) ≅ (t.stalkF Λ).obj G :=
  (cutQIso W V t ht hv G).symm ≪≫ cutTIso W t ht G

theorem cutStk_hom (W V : X.Opens) (t : GeomPt X) (ht : t.center ∈ W) (hv : t.center ∉ V) (G : EtSh Λ X) :
    (cutStk W V t ht hv G).hom = (cutQIso W V t ht hv G).inv ≫ (cutTIso W t ht G).hom :=
  rfl

/-- **`cutStk` is natural** in the sheaf (through `cutWVMap`). -/
theorem cutStk_natural (W V : X.Opens) (t : GeomPt X) (ht : t.center ∈ W) (hv : t.center ∉ V) {G G' : EtSh Λ X}
    (a : G ⟶ G') :
    (t.stalkF Λ).map (cutWVMap W V a) ≫ (cutStk W V t ht hv G').hom =
      (cutStk W V t ht hv G).hom ≫ (t.stalkF Λ).map a := by
  rw [cutStk_hom, cutStk_hom]
  have nQ : (cutQIso W V t ht hv G).hom ≫ (t.stalkF Λ).map (cutWVMap W V a) =
      (t.stalkF Λ).map (cutWVMap W ⊥ a) ≫ (cutQIso W V t ht hv G').hom := by
    rw [cutQIso_hom, cutQIso_hom, ← Functor.map_comp, ← Functor.map_comp, cutWVQLe_natural]
  have nT : (t.stalkF Λ).map (cutWVMap W ⊥ a) ≫ (cutTIso W t ht G').hom =
      (cutTIso W t ht G).hom ≫ (t.stalkF Λ).map a := by
    rw [cutTIso_hom, cutTIso_hom, ← Functor.map_comp, ← Functor.map_comp, cutTotal_natural]
  exact cutNat_gen _ _ (cutQIso W V t ht hv G).inv_hom_id _ _ _ (cutQIso W V t ht hv G').hom_inv_id _ _ _ _ nQ nT

theorem preimage_bot_opens (σ : X ≅ X) : (σ.inv ⁻¹ᵁ (⊥ : X.Opens) : X.Opens) = ⊥ := by
  ext x
  simp

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Ext =====
section

/-!
# S4-EtArith-P, part Pa6a (row P4-ARITH / A8): `H^0_c` of finitely many closed points

For a compactification `c : Cpt f` (`X ⊆ Z ⊆ P`, `P` proper), a finite set `S` of points of `X` that are closed in `P`
and a sheaf `F` on `X`:

* `isZero_mx_extCut`: `Q = i_* j_! (cut S F)` has zero stalks off `i (j S)`;
* `extCutStalkIso`: `Q_(i (j x)) ≅ F_x` for `x ∈ S` (`mapPtIso'`, `pushStalkIso`, `mapPtIso`, `lshStalkIso`,
  `cutStalkIso`);
* **`hcPtEquiv`**: `H^0_c(S, F) ≃+ ∏_{x ∈ S} F_x` when the closed points of `P` have trivial `Gal`
  (`PtSec.h0PtEquiv`), with `hcPtEquiv_apply`: the `x`-component is the stalk value at `i (j x)` read through
  `extCutStalkIso`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- `i_* j_! (cut S F)` has zero stalks off `i (j S)`. -/
theorem isZero_mx_extCut (S : Set X) (F : EtSh Λ X) (y : c.P) (hy : ∀ x ∈ S, c.i (c.j x) ≠ y) :
    IsZero (Cech.Mx ((c.ext Λ).obj (cut Λ S F)) y) := by
  by_cases h2 : y ∈ Set.range c.i
  · obtain ⟨w, rfl⟩ := h2
    refine StkTr.isZero_push_closed c.i Λ _ w ?_
    by_cases h3 : w ∈ Set.range c.j
    · obtain ⟨x, rfl⟩ := h3
      refine StkTr.isZero_lsh c.j _ x (isZero_stalk_cut S F _ ?_)
      rw [center_geomPtAt]
      exact fun hx => hy x hx rfl
    · exact lsh_stalk_isZero c.j Λ (geomPtAt w) (by rwa [center_geomPtAt]) _
  · exact push_stalk_isZero_of_not_mem Λ c.i (geomPtAt y) (by rwa [center_geomPtAt]) _

/-- **`(i_* j_! cut S F)_(i (j x)) ≅ F_x`** for `x ∈ S`. -/
def extCutStalkIso {S : Set X} (hS : IsLocallyClosed S) (F : EtSh Λ X) (x : X) (hx : x ∈ S) :
    stalk Λ ((c.ext Λ).obj (cut Λ S F)) (c.i (c.j x)) ≅ stalk Λ F x :=
  haveI := StkTr.isIso_residueFieldMap c.i (c.j x)
  (ptIsoSheafFiber Λ (StkTr.mapPtIso' c.i (c.j x))).app _ ≪≫
    (pushStalkIso Λ c.i (geomPtAt (c.j x))).app _ ≪≫
    (ptIsoSheafFiber Λ (StkTr.mapPtIso c.j x)).app _ ≪≫
    (lshStalkIso c.j Λ (geomPtAt x)).app _ ≪≫
    cutStalkIso hS F (geomPtAt x) (by rw [center_geomPtAt]; exact hx)

theorem injective_ji : Function.Injective (fun x : X => c.i (c.j x)) :=
  c.i.isClosedEmbedding.injective.comp c.j.isOpenEmbedding.injective

theorem isClosed_singleton_of_P {x : X} (hx : IsClosed ({c.i (c.j x)} : Set c.P)) : IsClosed ({x} : Set X) := by
  have h : (fun y : X => c.i (c.j y)) ⁻¹' {c.i (c.j x)} = {x} := by
    ext y
    exact (injective_ji c).eq_iff
  rw [← h]
  exact hx.preimage (c.i.continuous.comp c.j.continuous)

theorem isLocallyClosed_finset (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P)) :
    IsLocallyClosed (↑S : Set X) := by
  refine IsClosed.isLocallyClosed ?_
  have h : (↑S : Set X) = ⋃ x ∈ S, ({x} : Set X) := by
    ext y
    simp
  rw [h]
  exact Set.Finite.isClosed_biUnion S.finite_toSet (fun x hx => isClosed_singleton_of_P c (hS x hx))

open Classical in
/-- The image `i (j S) ⊆ P`. -/
def imPt (S : Finset X) : Finset c.P := S.image (fun x => c.i (c.j x))

/-- `S ≃ i (j S)`. -/
def imPtEquiv (S : Finset X) : S ≃ imPt c S :=
  Equiv.ofBijective (fun x => ⟨c.i (c.j x.1), by
      classical
      exact Finset.mem_image_of_mem _ x.2⟩)
    ⟨fun a b h => Subtype.ext (injective_ji c (congrArg Subtype.val h)), fun y => by
      classical
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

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

/-- The stalk map of a sheaf morphism on germs. -/
theorem stalkF_map_germ {S : Scheme.{u}} (s : GeomPt S) {F G : EtSh Λ S} (φ : F ⟶ G) (V : S.Etale)
    (b : s.point.fiber.obj V) (z : F.obj.obj (op V)) :
    ((s.stalkF Λ).map φ).hom ((s.point.toPresheafFiber V b F.obj).hom z) =
      (s.point.toPresheafFiber V b G.obj).hom ((φ.hom.app (op V)).hom z) := by
  have n := congrArg (fun k => k.hom z)
    (GrothendieckTopology.Point.toPresheafFiber_naturality (Φ := s.point) φ.hom V b)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n
  exact n

/-- Germs move along restrictions. -/
theorem germ_map {S : Scheme.{u}} (s : GeomPt S) (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) {V V' : S.Etale}
    (a : V ⟶ V') (b : s.point.fiber.obj V) (y : P.obj (op V')) :
    (s.point.toPresheafFiber V b P).hom ((P.map a.op).hom y) =
      (s.point.toPresheafFiber V' (s.point.fiber.map a b) P).hom y := by
  have n := congrArg (fun k => k.hom y) (GrothendieckTopology.Point.toPresheafFiber_w (Φ := s.point) a b P)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n
  exact n

theorem shc_apply {S : Scheme.{u}} {F G K : EtSh Λ S} (f : F ⟶ G) (g : G ⟶ K) (V : S.Etaleᵒᵖ)
    (y : F.obj.obj V) : ((f ≫ g).hom.app V).hom y = (g.hom.app V).hom ((f.hom.app V).hom y) :=
  rfl

theorem map_id_apply' {C : Type*} [Category C] (P : Cᵒᵖ ⥤ ModuleCat.{u} Λ) (V : C) (y : P.obj (op V)) :
    (P.map (𝟙 (op V))).hom y = y := by
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem liftOf_fMI_hom_fst {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X) (W : Y.Etale)
    (b : (s.map f).point.fiber.obj W) :
    (s.liftOf ((fiberMapIso f s).hom.app W b)).left ≫ pullback.fst W.hom f = ((s.map f).liftOf b).left := by
  have e := left_fiberMapIso_inv f s W ((fiberMapIso f s).hom.app W b)
  rw [fiberMapIso_inv_hom] at e
  exact e.symm

theorem liftOf_ptMor {S : Scheme.{u}} (s t : GeomPt S) (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω))
    (hσ : σ ≫ s.pt = t.pt) (U : S.Etale) (a : s.point.fiber.obj U) :
    (t.liftOf ((ptMor s t σ hσ).hom.app U a)).left = σ ≫ (s.liftOf a).left :=
  rfl

theorem liftOf_trPt {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁}
    {s₂ : GeomPt S₂} (m : SqMor g₁ g₂ s₁ s₂) (U : S₁.Etale) (a : s₁.point.fiber.obj U) :
    (s₂.liftOf (trPt m a)).left ≫ pullback.fst U.hom m.eS = m.σ ≫ (s₁.liftOf a).left :=
  liftOf_fMI_hom_fst m.eS s₂ U _

/-- Fibre elements over a double pull-back are determined by their `W`-component. -/
theorem fib2_ext {Xs X Y : Scheme.{u}} (ιX : Xs ⟶ X) (h : X ⟶ Y) (t : GeomPt Xs) (W : Y.Etale)
    {e₁ e₂ : t.point.fiber.obj ((etPull ιX).obj ((etPull h).obj W))}
    (H : (t.liftOf e₁).left ≫ pullback.fst ((etPull h).obj W).hom ιX ≫ pullback.fst W.hom h =
      (t.liftOf e₂).left ≫ pullback.fst ((etPull h).obj W).hom ιX ≫ pullback.fst W.hom h) : e₁ = e₂ := by
  have key : ∀ a b : Spec (CommRingCat.of t.Ω) ⟶ pullback (pullback.snd W.hom h) ιX,
      a ≫ pullback.fst _ _ ≫ pullback.fst _ _ = b ≫ pullback.fst _ _ ≫ pullback.fst _ _ →
      a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ → a = b := by
    intro a b h1 h2
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc] using h1
      · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h2]
    · exact h2
  exact fiber_ext t (key _ _ H ((Over.w (t.liftOf e₁)).trans (Over.w (t.liftOf e₂)).symm))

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

-- ===== S4.Def_RP_EtArith_P_H0Push =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cell of `i_*` (step IIIa)

* `pushStalkIso_hom_app`: `pushStalkIso` is `pullStalkIso⁻¹` followed by the stalk of the counit of `i^* ⊣ i_*`;
* **`stalkTr_bcCell`** (IIIa): for a square of closed immersions `h' ≫ ιY = ιX ≫ h` and geometric points
  `u₂ ⟶ u₁` (`σ`, `wZ`), the stalk transport along `ιY`, the stalk of `bcCell` and `pushStalkIso h'` equal
  `pushStalkIso h` followed by the stalk transport along `ιX` (proof: `bcCell_counit` and `stalkTr_sqQ`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Push

variable {Λ : Type u} [CommRing Λ]

theorem pushStalkIso_hom_app {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (t : GeomPt Z)
    (H : EtSh Λ Z) :
    (pushStalkIso Λ i t).hom.app H =
      (pullStalkIso i Λ t).inv.app ((push i Λ).obj H) ≫ (t.stalkF Λ).map ((pullAdj i Λ).counit.app H) := by
  simp [pushStalkIso]

end Push

end RamanujanPetersson.EtArithP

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

theorem key_gen {𝒞 : Type u₁} [Category.{v₁} 𝒞] {A0 A1 B0 B1 B2 : 𝒞} (p : A0 ⟶ A1) (pi : A1 ⟶ A0)
    (hp : p ≫ pi = 𝟙 _) (sb : A1 ⟶ B1) (p'i : B1 ⟶ B0) (p' : B0 ⟶ B1) (hp' : p'i ≫ p' = 𝟙 _)
    (q : B0 ⟶ B2) (q' : B2 ⟶ B0) (hq : q ≫ q' = 𝟙 _) (sa : A0 ⟶ B2)
    (h : sb ≫ p'i ≫ q = pi ≫ sa) : p ≫ sb = sa ≫ q' ≫ p' := by
  calc p ≫ sb = p ≫ (sb ≫ p'i ≫ q) ≫ q' ≫ p' := by
        simp only [Category.assoc, reassoc_of% hq, hp', Category.comp_id]
    _ = sa ≫ q' ≫ p' := by rw [h]; simp only [Category.assoc, reassoc_of% hp]

theorem chase_gen {𝒞 : Type u₁} [Category.{v₁} 𝒞] {A B C D E E2 E3 E' E'' : 𝒞} (u1 : A ⟶ B) (p : B ⟶ C)
    (sb : C ⟶ D) (sa : A ⟶ E) (u2 : E ⟶ E2) (p2 : E2 ⟶ E3) (l : E3 ⟶ D) (sa' : B ⟶ E') (q : E' ⟶ E'')
    (p3 : E'' ⟶ D) (v : E ⟶ E') (r : E2 ⟶ E'') (hkey : p ≫ sb = sa' ≫ q ≫ p3) (hnat : u1 ≫ sa' = sa ≫ v)
    (hpsi : p2 ≫ l = r ≫ p3) (hunit : v ≫ q = u2 ≫ r) : (u1 ≫ p) ≫ sb = sa ≫ (u2 ≫ p2) ≫ l := by
  rw [Category.assoc, hkey, reassoc_of% hnat, reassoc_of% hunit]
  simp only [Category.assoc, hpsi]

theorem chase3_gen {𝒞 : Type u₁} [Category.{v₁} 𝒞] {A B C D E V W1 W2 Z2 : 𝒞} (L1 : A ⟶ B) (pi1 : B ⟶ C)
    (sP : C ⟶ D) (bc : D ⟶ E) (pt : E ⟶ V) (sX : A ⟶ W1) (L2 : W1 ⟶ W2) (pi2 : W2 ⟶ V) (ps1 : C ⟶ B)
    (sZ : B ⟶ Z2) (ps2 : E ⟶ Z2) (pi2' : Z2 ⟶ E) (tj : Z2 ⟶ W2) (hIIIa : sP ≫ bc ≫ ps2 = ps1 ≫ sZ)
    (h1 : pi1 ≫ ps1 = 𝟙 _) (h2 : ps2 ≫ pi2' = 𝟙 _) (hN : pi2' ≫ pt = tj ≫ pi2) (hB : L1 ≫ sZ ≫ tj = sX ≫ L2) :
    (L1 ≫ pi1) ≫ sP ≫ bc ≫ pt = sX ≫ L2 ≫ pi2 := by
  have hA : pi1 ≫ sP ≫ bc = sZ ≫ pi2' := by
    calc pi1 ≫ sP ≫ bc = pi1 ≫ (sP ≫ bc ≫ ps2) ≫ pi2' := by
          simp only [Category.assoc, h2, Category.comp_id]
      _ = sZ ≫ pi2' := by rw [hIIIa]; simp only [Category.assoc, reassoc_of% h1]
  calc (L1 ≫ pi1) ≫ sP ≫ bc ≫ pt = L1 ≫ (pi1 ≫ sP ≫ bc) ≫ pt := by simp only [Category.assoc]
    _ = L1 ≫ sZ ≫ pi2' ≫ pt := by rw [hA, Category.assoc]
    _ = sX ≫ L2 ≫ pi2 := by rw [hN, reassoc_of% hB]

theorem tail_gen {𝒞 : Type u₁} [Category.{v₁} 𝒞] {A B C D E : 𝒞} (f : A ⟶ B) (s : B ⟶ C) (g1 : A ⟶ D)
    (g2 : D ⟶ E) (c : E ⟶ C) (c' : C ⟶ E) (h : f ≫ s = g1 ≫ g2 ≫ c) (hc : c ≫ c' = 𝟙 _) :
    f ≫ s ≫ c' = g1 ≫ g2 := by
  rw [← Category.assoc f, h]
  simp only [Category.assoc, hc, Category.comp_id]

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

/-- **The stalk of `j_! F` at `t ≫ j`**: the stalk of the unit `F ⟶ j^* j_! F`, then `pullStalkIso`. -/
def lshStk {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (t : GeomPt U) (F : EtSh Λ U) :
    (t.stalkF Λ).obj F ≅ ((t.map j).stalkF Λ).obj ((lsh j Λ).obj F) :=
  (t.stalkF Λ).mapIso (asIso ((lshPullAdj j Λ).unit.app F)) ≪≫ (pullStalkIso j Λ t).app ((lsh j Λ).obj F)

theorem lshStk_hom {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (t : GeomPt U) (F : EtSh Λ U) :
    (lshStk j t F).hom =
      (t.stalkF Λ).map ((lshPullAdj j Λ).unit.app F) ≫ (pullStalkIso j Λ t).hom.app ((lsh j Λ).obj F) :=
  rfl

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

theorem unit_lshCell' (F : EtSh Λ U) :
    (pull a Λ).map ((lshPullAdj j Λ).unit.app F) ≫
        (Mate.sqQ (Λ := Λ) a b j j' w.symm).inv.app ((lsh j Λ).obj F) =
      (lshPullAdj j' Λ).unit.app ((pull a Λ).obj F) ≫ (pull j' Λ).map ((lshCell Λ j b a j' w).app F) := by
  rw [← sqQ_flip_nt j b a j' w]
  exact unit_lshCell j b a j' w F

theorem unit_lshCell_stalk (F : EtSh Λ U) (t₂ : GeomPt U') :
    (t₂.stalkF Λ).map ((pull a Λ).map ((lshPullAdj j Λ).unit.app F)) ≫
        (t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) a b j j' w.symm).inv.app ((lsh j Λ).obj F)) =
      (t₂.stalkF Λ).map ((lshPullAdj j' Λ).unit.app ((pull a Λ).obj F)) ≫
        (t₂.stalkF Λ).map ((pull j' Λ).map ((lshCell Λ j b a j' w).app F)) := by
  have h := congrArg (fun φ => (t₂.stalkF Λ).map φ) (unit_lshCell' j b a j' w F)
  simp only [Functor.map_comp] at h
  exact h

end Lsh

section Ext

variable {Λ : Type u} [CommRing Λ]

/-- **The stalk of `c.ext F = i_* j_! F` at the image `t ≫ j ≫ i` of a geometric point `t` of `X`.** -/
def extStk {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (t : GeomPt X) (F : EtSh Λ X) :
    (t.stalkF Λ).obj F ≅ (((t.map c.j).map c.i).stalkF Λ).obj ((c.ext Λ).obj F) :=
  lshStk c.j t F ≪≫ ((pushStalkIso Λ c.i (t.map c.j)).app ((lsh c.j Λ).obj F)).symm

theorem extStk_hom {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (t : GeomPt X) (F : EtSh Λ X) :
    (extStk c t F).hom = (lshStk c.j t F).hom ≫ (pushStalkIso Λ c.i (t.map c.j)).inv.app ((lsh c.j Λ).obj F) :=
  rfl

end Ext

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Frob =====
section

/-!
# S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)

* `extStk_natural` (IIId): `extStk` is natural in the sheaf;
* `frobMor`: the morphism identity behind the formula (IIIc `stalkTr_extTr`, IIId, IV `stalkTr_cutWVSig`,
  `cutStk_natural`);
* **`cutExt_arithE`** (V): for σ-stable opens `W`, `V`, a Weil sheaf `A` over `d.eX` and geometric points
  `t₂ ⟶ t₁` over `d.eX` with centres in `W \ V`, the `t₂`-component (`cutStk ∘ extStk⁻¹ ∘ evG` at `t₂ ≫ j ≫ i`) of
  `arithE d (cutWVW A) 0 α` is the Weil stalk transport (`stalkTr` along `d.eX`, then `φ`) of the `t₁`-component of `α`.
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

universe v₁ u₁

theorem natE_gen {𝒞 : Type u₁} [Category.{v₁} 𝒞] {A B C D E A' B' C' : 𝒞} (u : A ⟶ B) (p : B ⟶ C) (pi : C ⟶ D)
    (mP : D ⟶ E) (sa : A ⟶ A') (u' : A' ⟶ B') (p' : B' ⟶ C') (pi' : C' ⟶ E) (mu : C ⟶ C') (v : B ⟶ B')
    (hPS : pi ≫ mP = mu ≫ pi') (hPSI : p ≫ mu = v ≫ p') (hU : u ≫ v = sa ≫ u') :
    ((u ≫ p) ≫ pi) ≫ mP = sa ≫ (u' ≫ p') ≫ pi' := by
  simp only [Category.assoc]
  rw [hPS, reassoc_of% hPSI, reassoc_of% hU]

theorem frob_gen {𝒞 : Type u₁} [Category.{v₁} 𝒞] {A P1 Q2 R2 R2' B2 C2 B2' B3 C3 C1 : 𝒞} (e1h : A ⟶ P1)
    (e1i : P1 ⟶ A) (he1 : e1i ≫ e1h = 𝟙 _) (SP : P1 ⟶ Q2) (x : Q2 ⟶ R2) (y : R2 ⟶ R2') (e2i : R2' ⟶ B2)
    (cut2 : B2 ⟶ C2) (SX' : A ⟶ B2') (e2'h : B2' ⟶ R2) (φs : B2' ⟶ B2) (e2h : B2 ⟶ R2')
    (he2 : e2h ≫ e2i = 𝟙 _) (sigi : B2' ⟶ B3) (mφ : B3 ⟶ B2) (cut2' : B3 ⟶ C3) (cut1 : A ⟶ C1) (SXG : C1 ⟶ C3)
    (sφ : C3 ⟶ C2) (hIIIc : e1h ≫ SP ≫ x = SX' ≫ e2'h) (hIIId : e2'h ≫ y = φs ≫ e2h) (hφ : φs = sigi ≫ mφ)
    (hIVb : SX' ≫ sigi ≫ cut2' = cut1 ≫ SXG) (hIVa : mφ ≫ cut2 = cut2' ≫ sφ) :
    SP ≫ x ≫ y ≫ e2i ≫ cut2 = e1i ≫ cut1 ≫ SXG ≫ sφ := by
  have h1 : SP ≫ x = e1i ≫ SX' ≫ e2'h := by rw [← hIIIc, reassoc_of% he1]
  rw [reassoc_of% h1, reassoc_of% hIIId, reassoc_of% he2, hφ]
  simp only [Category.assoc]
  rw [hIVa, reassoc_of% hIVb]

theorem elem5_gen {R : Type u₁} [Ring R] {M0 M1 M2 M3 M4 M5 N1 N2 N3 : ModuleCat.{v₁} R}
    (f1 : M0 ⟶ M1) (f2 : M1 ⟶ M2) (f3 : M2 ⟶ M3) (f4 : M3 ⟶ M4) (f5 : M4 ⟶ M5)
    (g1 : M0 ⟶ N1) (g2 : N1 ⟶ N2) (g3 : N2 ⟶ N3) (g4 : N3 ⟶ M5)
    (h : f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 = g1 ≫ g2 ≫ g3 ≫ g4) (x : M0) :
    f5.hom (f4.hom (f3.hom (f2.hom (f1.hom x)))) = g4.hom (g3.hom (g2.hom (g1.hom x))) := by
  have := congrArg (fun φ => φ.hom x) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this

end Gen

variable {Λ : Type u} [CommRing Λ]

theorem extTrApp_hom {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
    (d : CptIso c₂ c₁) (F : EtSh Λ X₁) : (extTrApp d Λ F).hom = (extTr d Λ).hom.app F :=
  Iso.app_hom (extTr d Λ) F

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Orb =====
section

/-!
# S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)

For a locally closed `S ⊆ X` and a `K`-point `p : Spec K ⟶ X` (`K` separably closed) with centre in `S`:

* `hcCmp c hS p hp F : H^0_c(S, F) →+ F_(kPt p)`, the component `cutStk ∘ extStk⁻¹ ∘ evG` at `p ≫ j ≫ i`;
* **`hcCmp_arithHE`**: for σ-stable `S` and a Weil sheaf `A` over `d.eX`, the component of `arithHE d hS A 0 α` at
  the σ-moved point `movePt p` is the Weil stalk transport `stkT` of the component of `α` at `p`;
* `orbK τ σ s i`: the σ-orbit of `s` (`orbK s (i+1) = movePt (orbK s i)` by definition; `orbK_eq`: it is `orbitPt`);
  **`hcOrb_arithHE`**: along the orbit, the Frobenius is the shift `i ↦ i + 1` twisted by `stkT` (stalk transport then
  `φ`);
* **`hcOrbEquiv`**: when the centres of `orbK s i`, `i < n`, enumerate the finite set `S` bijectively (closed points of
  `P`, trivial Galois groups at closed points of `P`, `K` separable over the residue fields), the components give
  `H^0_c(S, F) ≃+ ∏_{i < n} F_(kPt (orbK s i))` (via `hcPtEquiv` and `evG_kPt`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

variable {K : Type u} [Field K] [IsSepClosed K]

theorem center_kPt {Y : Scheme.{u}} (p : Spec (CommRingCat.of K) ⟶ Y) : (kPt p).center = ptCtr p := by
  show p default = p (IsLocalRing.closedPoint K)
  exact congrArg (fun z => p z) (Subsingleton.elim _ _)

/-- **The σ-orbit of a `K`-point**, with `orbK s (i + 1) = movePt (orbK s i)` by definition. -/
def orbK (τ : K ≃+* K) {Y : Scheme.{u}} (σ : Y ≅ Y) (s : Spec (CommRingCat.of K) ⟶ Y) :
    ℕ → (Spec (CommRingCat.of K) ⟶ Y)
  | 0 => s
  | i + 1 => movePt (sigK τ) σ (orbK τ σ s i)

section Bij

end Bij

end RamanujanPetersson.EtArithP

end

end


