-- Prove2me | Definitions.hex_4b.hex_d6.Def_RPLib_FX_EtArithP_005
-- name    : RPLib_FX_EtArithP_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:41:13.702169+00:00
-- url     : https://prove2.me/theorems/4bd6f82e-b3e5-5993-b448-311052c5621f
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 005
-- statement:
--   File 005 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtCompact_ChAmb`: S4-EtCompact, part 7: closed change of ambient (E0Probe P2d)
--   * `S4.Def_RP_EtArith_A_CutPush`: S4-EtArith-A, part 8 (row P15-FROB, cut transport): `i_*` commutes with cuts, naturally
--   * `S4.Def_RP_EtArith_A_SigCut`: S4-EtArith-A, part 9 (row P15-FROB): σ-transport of cuts, natural in the sheaf and the opens
--   * `S4.Def_RP_EtArith_A_SigWV`: S4-EtArith-A, part 10 (row P15-FROB): Weil structures on cuts by σ-stable opens
--   * `S4.Def_RP_EtArith_A_ArithF`: S4-EtArith-A, part 12 (row P15-FROB): `arith` on `H^n_c(S, -)`
--   * `S4.Def_RP_EtArith_A_ArithM`: S4-EtArith-A, part 15 (row P15-FROB): `HcMap` and the total cut as Weil maps
--   * `S4.Def_RP_EtArith_P_H0Cut`: S4-EtArith-P, part Pa6d (row A8): stalks of `cutWV W V G` at points of `W \ V` (step IV)
--   * `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_0e.hex_11.Def_RPLib_FX_EtArithA_005
import Definitions.hex_58.hex_29.Def_RPLib_FX_EtArithP_001
import Definitions.hex_f8.hex_48.Def_RPLib_FX_EtArithP_002

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 005

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H0`: S4-EtCompact, O9a: `H⁰` of a lisse sheaf on `Spec A` is the invariants of its generic stalk
* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtCompact_ChAmb`: S4-EtCompact, part 7: closed change of ambient (E0Probe P2d)
* `S4.Def_RP_EtArith_A_CutPush`: S4-EtArith-A, part 8 (row P15-FROB, cut transport): `i_*` commutes with cuts, naturally
* `S4.Def_RP_EtArith_A_SigCut`: S4-EtArith-A, part 9 (row P15-FROB): σ-transport of cuts, natural in the sheaf and the opens
* `S4.Def_RP_EtArith_A_SigWV`: S4-EtArith-A, part 10 (row P15-FROB): Weil structures on cuts by σ-stable opens
* `S4.Def_RP_EtArith_A_ArithF`: S4-EtArith-A, part 12 (row P15-FROB): `arith` on `H^n_c(S, -)`
* `S4.Def_RP_EtArith_A_ArithM`: S4-EtArith-A, part 15 (row P15-FROB): `HcMap` and the total cut as Weil maps
* `S4.Def_RP_EtArith_P_H0Cut`: S4-EtArith-P, part Pa6d (row A8): stalks of `cutWV W V G` at points of `W \ V` (step IV)
* `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
-/

set_option autoImplicit false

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

theorem h0Eval_apply (G : EtSh Λ X) (x : X) (α : H Λ G 0) :
    h0Eval Λ G x α = (((geomPtAt x).stalkF Λ).map (Abelian.Ext.addEquiv₀ α)).hom (oneStalk Λ x) := rfl

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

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

/-- **The stalk value of `ofSec q` is the germ of `q`.** -/
theorem h0Eval_ofSec {F : EtSh Λ Y} (q : F.obj.obj (op (etId Y))) (y : Y) :
    h0Eval Λ F y (Abelian.Ext.addEquiv₀.symm (ofSec q)) =
      ((geomPtAt y).point.toPresheafFiber (etId Y) (geomPtAt y).top F.obj).hom q := by
  rw [h0Eval_apply, AddEquiv.apply_symm_apply, stalk_sc (ofSec q) y (etId Y) (geomPtAt y).top, sc_ofSec]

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

end Family

section ChAmb

variable {Λ : Type u} [CommRing Λ] {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

variable (V : X.Opens) (G : EtSh Λ Z)

/-- `(i_* G) / j_! j^* (i_* G) ⟶ i_* (G / j'_! j'^* G)`. -/
def pushQuotCut : quotCut Λ V ((push i Λ).obj G) ⟶ (push i Λ).obj (quotCut Λ (i ⁻¹ᵁ V) G) :=
  cokernel.desc _ ((push i Λ).map (quotCutπ Λ (i ⁻¹ᵁ V) G)) (by
    rw [← pushOpenCut_comp, Category.assoc, ← Functor.map_comp,
      openCutι_comp_quotCutπ (le_refl _) G, Functor.map_zero, comp_zero])

@[reassoc]
theorem quotCutπ_comp_pushQuotCut :
    quotCutπ Λ V ((push i Λ).obj G) ≫ pushQuotCut i V G = (push i Λ).map (quotCutπ Λ (i ⁻¹ᵁ V) G) :=
  cokernel.π_desc _ _ _

theorem isIso_stalk_pushQuotCut (t : GeomPt Z) (ht : t.center ∉ i ⁻¹ᵁ V) :
    IsIso (((t.map i).stalkF Λ).map (pushQuotCut i V G)) := by
  have h1 : IsIso (((t.map i).stalkF Λ).map ((push i Λ).map (quotCutπ Λ (i ⁻¹ᵁ V) G))) :=
    (isIso_stalk_push_map_iff i t _).2 (isIso_stalk_quotCutπ (i ⁻¹ᵁ V) G t ht)
  have h2 : IsIso (((t.map i).stalkF Λ).map (quotCutπ Λ V ((push i Λ).obj G))) :=
    isIso_stalk_quotCutπ V _ (t.map i) (by rw [center_map']; exact ht)
  have h3 : IsIso (((t.map i).stalkF Λ).map (quotCutπ Λ V ((push i Λ).obj G)) ≫
      ((t.map i).stalkF Λ).map (pushQuotCut i V G)) := by
    rw [← Functor.map_comp, quotCutπ_comp_pushQuotCut]; exact h1
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    (((t.map i).stalkF Λ).map (quotCutπ Λ V ((push i Λ).obj G))) _ h2 h3

variable (W : X.Opens)

/-- **Cutting commutes with `i_*`**: `cutWV W V (i_* G) ⟶ i_* (cutWV (i⁻¹W) (i⁻¹V) G)`. -/
def pushCutWV :
    cutWV Λ W V ((push i Λ).obj G) ⟶ (push i Λ).obj (cutWV Λ (i ⁻¹ᵁ W) (i ⁻¹ᵁ V) G) :=
  openCutMap W (pushQuotCut i V G) ≫ pushOpenCut i W (quotCut Λ (i ⁻¹ᵁ V) G)

instance isIso_pushCutWV : IsIso (pushCutWV i V G W) := by
  refine isIso_of_family (cutPts i) (cutPts_cover i) _ (fun k => ?_)
  cases k with
  | inl z =>
    show IsIso ((((geomPtAt z).map i).stalkF Λ).map
      (openCutMap W (pushQuotCut i V G) ≫ pushOpenCut i W (quotCut Λ (i ⁻¹ᵁ V) G)))
    have hc : ((geomPtAt z).map i).center = i z := by
      rw [center_map', center_geomPtAt]
    by_cases hW : z ∈ i ⁻¹ᵁ W
    · by_cases hV : z ∈ i ⁻¹ᵁ V
      · exact isIso_of_isZero' _
          (isZero_stalk_cutWV_of_mem _ _ (by rw [hc]; exact hW) (by rw [hc]; exact hV))
          ((isZero_stalk_push_iff i _ _).2 (isZero_stalk_cutWV_of_mem G _
            (mem_center_geomPtAt hW) (mem_center_geomPtAt hV)))
      · have h1 := isIso_stalk_openCutMap W (pushQuotCut i V G) ((geomPtAt z).map i)
          (by rw [hc]; exact hW) (isIso_stalk_pushQuotCut i V G _ (not_mem_center_geomPtAt hV))
        have h2 := isIso_stalk_pushOpenCut i W (quotCut Λ (i ⁻¹ᵁ V) G) (geomPtAt z)
          (mem_center_geomPtAt hW)
        rw [Functor.map_comp]
        exact IsIso.comp_isIso' h1 h2
    · exact isIso_of_isZero' _ (isZero_stalk_cutWV_of_not_mem _ _ (by rw [hc]; exact hW))
        ((isZero_stalk_push_iff i _ _).2 (isZero_stalk_cutWV_of_not_mem G _
          (not_mem_center_geomPtAt hW)))
  | inr y =>
    have hy : ((cutPts i (.inr y)).center) ∉ Set.range i := by
      show ((geomPtAt y).map (complOpens i).ι).center ∉ Set.range i
      rw [center_map', center_geomPtAt]
      exact Set.disjoint_left.1 (disjoint_complOpens i) (Set.mem_range_self y)
    have h0 := push_stalk_isZero_of_not_mem Λ i _ hy G
    refine isIso_of_isZero' _ ?_ (push_stalk_isZero_of_not_mem Λ i _ hy _)
    by_cases hW : (cutPts i (.inr y)).center ∈ W
    · by_cases hV : (cutPts i (.inr y)).center ∈ V
      · exact isZero_stalk_cutWV_of_mem _ _ hW hV
      · exact h0.of_iso (cutWVStalkIso _ _ hW hV)
    · exact isZero_stalk_cutWV_of_not_mem _ _ hW

/-- The isomorphism `cutWV W V (i_* G) ≅ i_* (cutWV (i⁻¹W) (i⁻¹V) G)`. -/
def pushCutWVIso :
    cutWV Λ W V ((push i Λ).obj G) ≅ (push i Λ).obj (cutWV Λ (i ⁻¹ᵁ W) (i ⁻¹ᵁ V) G) :=
  asIso (pushCutWV i V G W)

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

/-- `pushQuotCut` commutes with growing `V`. -/
theorem pushQuotCut_quotCutLe {V V' : X.Opens} (h : V ≤ V') (G : EtSh Λ Z) :
    quotCutLe h ((push i Λ).obj G) ≫ pushQuotCut i V' G =
      pushQuotCut i V G ≫ (push i Λ).map (quotCutLe (V := i ⁻¹ᵁ V) (V' := i ⁻¹ᵁ V')
        (Scheme.Hom.preimage_mono i h) G) := by
  refine coequalizer.hom_ext ?_
  change quotCutπ Λ V ((push i Λ).obj G) ≫ _ = quotCutπ Λ V ((push i Λ).obj G) ≫ _
  rw [quotCutπ_comp_quotCutLe_assoc, quotCutπ_comp_pushQuotCut,
    quotCutπ_comp_pushQuotCut_assoc, ← Functor.map_comp, quotCutπ_comp_quotCutLe]

variable (V : X.Opens) (G : EtSh Λ Z) (W : X.Opens)

/-- The characterizing equation of `pushCutWVIso` (against the mono `openCutι`). -/
@[reassoc]
theorem pushCutWVIso_hom_ι :
    (pushCutWVIso i V G W).hom ≫ (push i Λ).map (openCutι Λ (i ⁻¹ᵁ W) (quotCut Λ (i ⁻¹ᵁ V) G)) =
      openCutι Λ W (quotCut Λ V ((push i Λ).obj G)) ≫ pushQuotCut i V G := by
  simp only [pushCutWVIso, asIso_hom, pushCutWV, Category.assoc, pushOpenCut_comp, openCutMap_comp]

/-- **`pushCutWVIso` commutes with growing `V`** (the map `g` of the excision complex). -/
theorem pushCutWVIso_quotCutLe {V' : X.Opens} (h : V ≤ V') :
    openCutMap W (quotCutLe h ((push i Λ).obj G)) ≫ (pushCutWVIso i V' G W).hom =
      (pushCutWVIso i V G W).hom ≫
        (push i Λ).map (openCutMap (i ⁻¹ᵁ W) (quotCutLe (Scheme.Hom.preimage_mono i h) G)) := by
  rw [← cancel_mono ((push i Λ).map (openCutι Λ (i ⁻¹ᵁ W) (quotCut Λ (i ⁻¹ᵁ V') G))), Category.assoc,
    pushCutWVIso_hom_ι, Category.assoc, ← Functor.map_comp, openCutMap_comp, openCutMap_comp_assoc,
    Functor.map_comp, pushCutWVIso_hom_ι_assoc, pushQuotCut_quotCutLe]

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

end Paste

section Nat

end Nat

section Stable

end Stable

section CutWV

end CutWV

section PushWV

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (V : X.Opens) (G : EtSh Λ Z) (W : X.Opens)

/-- `pushCutWVIso` commutes with `cutWVQLe` (`cutWV` form of `pushCutWVIso_quotCutLe`). -/
theorem pushCutWVIso_cutWVQLe {V' : X.Opens} (h : V ≤ V') :
    cutWVQLe W h ((push i Λ).obj G) ≫ (pushCutWVIso i V' G W).hom =
      (pushCutWVIso i V G W).hom ≫ (push i Λ).map (cutWVQLe (i ⁻¹ᵁ W) (preLe i h) G) :=
  pushCutWVIso_quotCutLe i V G W h

end PushWV

section Sig

variable {X : Scheme.{u}} (σ : X ≅ X)

/-- **σ-transport of `cutWV`**: `cutWV W V (σ^* G) ≅ σ^* (cutWV (σ⁻¹ ⁻¹ W) (σ⁻¹ ⁻¹ V) G)`. -/
def cutWVSig0 (W V : X.Opens) (G : EtSh Λ X) :
    cutWV Λ W V ((pull σ.hom Λ).obj G) ≅ (pull σ.hom Λ).obj (cutWV Λ (σ.inv ⁻¹ᵁ W) (σ.inv ⁻¹ᵁ V) G) :=
  (cutWVFunctor Λ W V).mapIso ((pullIsoPushInv Λ σ).app G) ≪≫ pushCutWVIso σ.inv V G W ≪≫
    ((pullIsoPushInv Λ σ).app _).symm

theorem cutWVSig0_hom (W V : X.Opens) (G : EtSh Λ X) :
    (cutWVSig0 σ W V G).hom =
      cutWVMap W V ((pullIsoPushInv Λ σ).hom.app G) ≫ (pushCutWVIso σ.inv V G W).hom ≫
        (pullIsoPushInv Λ σ).inv.app (cutWV Λ (σ.inv ⁻¹ᵁ W) (σ.inv ⁻¹ᵁ V) G) :=
  rfl

/-- **`cutWVSig0` commutes with growing `V`** (the map `g` of the excision complex). -/
theorem cutWVSig0_cutWVQLe (W : X.Opens) {V V' : X.Opens} (h : V ≤ V') (G : EtSh Λ X) :
    cutWVQLe W h ((pull σ.hom Λ).obj G) ≫ (cutWVSig0 σ W V' G).hom =
      (cutWVSig0 σ W V G).hom ≫
        (pull σ.hom Λ).map (cutWVQLe (σ.inv ⁻¹ᵁ W) (preLe σ.inv h) G) := by
  rw [cutWVSig0_hom, cutWVSig0_hom]
  exact paste3 (cutWVQLe_natural W h ((pullIsoPushInv Λ σ).hom.app G))
    (pushCutWVIso_cutWVQLe σ.inv V G W h) ((pullIsoPushInv Λ σ).inv.naturality _)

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

end Gen

section Congr

end Congr

section Stable

variable {X : Scheme.{u}} (σ : X ≅ X) {W V : X.Opens} (hW : (σ.inv ⁻¹ᵁ W : X.Opens) = W)
  (hV : (σ.inv ⁻¹ᵁ V : X.Opens) = V)

/-- **σ-transport of `cutWV` for σ-stable opens**: `cutWV W V (σ^* G) ≅ σ^* (cutWV W V G)`. -/
def cutWVSig (G : EtSh Λ X) : cutWV Λ W V ((pull σ.hom Λ).obj G) ≅ (pull σ.hom Λ).obj (cutWV Λ W V G) :=
  cutWVSig0 σ W V G ≪≫ (pull σ.hom Λ).mapIso (cutWVCongr hW hV G)

theorem cutWVSig_hom (G : EtSh Λ X) :
    (cutWVSig σ hW hV G).hom = (cutWVSig0 σ W V G).hom ≫ (pull σ.hom Λ).map (cutWVCongr hW hV G).hom :=
  rfl

/-- `cutWVSig` commutes with `cutWVQLe` (σ-stable `V ≤ V'`). -/
theorem cutWVSig_cutWVQLe {V' : X.Opens} (hV' : (σ.inv ⁻¹ᵁ V' : X.Opens) = V') (h : V ≤ V') (G : EtSh Λ X) :
    cutWVQLe W h ((pull σ.hom Λ).obj G) ≫ (cutWVSig σ hW hV' G).hom =
      (cutWVSig σ hW hV G).hom ≫ (pull σ.hom Λ).map (cutWVQLe W h G) := by
  rw [cutWVSig_hom, cutWVSig_hom]
  exact paste2 (cutWVSig0_cutWVQLe σ W h G)
    (map_sq (pull σ.hom Λ) (cutWVCongr_cutWVQLe hW hV hV' (preLe σ.inv h) h G))

/-- **The Weil sheaf `cutWV W V A`** of a Weil sheaf `A` on `(X, σ)`, for σ-stable opens. -/
def cutWVW (A : WeilSh Λ σ) : WeilSh Λ σ where
  G := cutWV Λ W V A.G
  φ := (cutWVSig σ hW hV A.G).symm ≪≫ cutWVMapIso W V A.φ

theorem cutWVW_G (A : WeilSh Λ σ) : (cutWVW σ hW hV A).G = cutWV Λ W V A.G :=
  rfl

theorem cutWVW_φ_hom (A : WeilSh Λ σ) :
    (cutWVW σ hW hV A).φ.hom = (cutWVSig σ hW hV A.G).inv ≫ cutWVMap W V A.φ.hom :=
  rfl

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

/-- **The arithmetic Frobenius on `H^n_c(S, A)`** for a σ-stable `S` (via the Weil sheaf `cut S A`). -/
def arithHE {S : Set X} (hS : d.eX.inv ⁻¹' S = S) (A : WeilSh Λ d.eX) (n : ℕ) :
    c.Hc Λ S A.G n ≃+ c.Hc Λ S A.G n :=
  arithE d (cutWVW d.eX (preimage_cutOpen' d hS) (preimage_cutCompl' d hS) A) n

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

/-- `cutTotal` commutes with `pushCutWVIso`. -/
theorem pushCutWVIso_cutTotal {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (W V : X.Opens)
    (hV : ∀ x : X, x ∉ V) (G : EtSh Λ Z) :
    (pushCutWVIso i V G W).hom ≫ (push i Λ).map (cutTotal (i ⁻¹ᵁ W) (i ⁻¹ᵁ V) (fun z hz => hV (i z) hz) G) =
      cutTotal W V hV ((push i Λ).obj G) := by
  have := isIso_quotCutπ_of_forall (i ⁻¹ᵁ V) G (fun z hz => hV (i z) hz)
  have : IsIso ((push i Λ).map (quotCutπ Λ (i ⁻¹ᵁ V) G)) := Functor.map_isIso _ _
  have : Mono ((push i Λ).map (quotCutπ Λ (i ⁻¹ᵁ V) G)) := IsIso.mono_of_iso _
  rw [← cancel_mono ((push i Λ).map (quotCutπ Λ (i ⁻¹ᵁ V) G)), Category.assoc, ← Functor.map_comp,
    cutTotal_π, pushCutWVIso_hom_ι, ← quotCutπ_comp_pushQuotCut, cutTotal_π_assoc]

variable (σ : X ≅ X) {W V : X.Opens} (hW : (σ.inv ⁻¹ᵁ W : X.Opens) = W) (hV : (σ.inv ⁻¹ᵁ V : X.Opens) = V)
  (h0 : ∀ x : X, x ∉ V)

/-- `cutTotal` commutes with `cutWVSig`. -/
theorem cutWVSig_cutTotal (G : EtSh Λ X) :
    (cutWVSig σ hW hV G).hom ≫ (pull σ.hom Λ).map (cutTotal W V h0 G) = cutTotal W V h0 ((pull σ.hom Λ).obj G) := by
  have h0' : ∀ x : X, x ∉ (σ.inv ⁻¹ᵁ V : X.Opens) := fun x hx => h0 (σ.inv x) hx
  have e1 := cutTotal_congr hW hV h0' h0 G
  have e2 := (pullIsoPushInv Λ σ).inv.naturality (cutTotal (σ.inv ⁻¹ᵁ W) (σ.inv ⁻¹ᵁ V) h0' G)
  have e3 := pushCutWVIso_cutTotal σ.inv W V h0 G
  have e4 := cutTotal_natural W V h0 ((pullIsoPushInv Λ σ).hom.app G)
  rw [cutWVSig_hom, cutWVSig0_hom, Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp, e1,
    ← e2, ← Category.assoc ((pushCutWVIso σ.inv V G W).hom), e3, ← Category.assoc, e4, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

end Total

section Univ

end Univ

end RamanujanPetersson.EtArithA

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

end Gen

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **(IV) `cutStk` against the stalk transport and `cutWVSig`** (σ-stable `W`, `V`; a square over `σ`). -/
theorem stalkTr_cutWVSig (σ : X ≅ X) {W V : X.Opens} (hW : (σ.inv ⁻¹ᵁ W : X.Opens) = W)
    (hV : (σ.inv ⁻¹ᵁ V : X.Opens) = V) (s₁ s₂ : GeomPt X)
    (σ' : Spec (CommRingCat.of s₂.Ω) ⟶ Spec (CommRingCat.of s₁.Ω)) (w : s₂.pt ≫ σ.hom = σ' ≫ s₁.pt)
    (h₁ : s₁.center ∈ W) (hv₁ : s₁.center ∉ V) (h₂ : s₂.center ∈ W) (hv₂ : s₂.center ∉ V) (G : EtSh Λ X) :
    (ptSq σ.hom s₁ s₂ σ' w).stalkTr (cutWV Λ W V G) ≫ (s₂.stalkF Λ).map (cutWVSig σ hW hV G).inv ≫
        (cutStk W V s₂ h₂ hv₂ ((pull σ.hom Λ).obj G)).hom =
      (cutStk W V s₁ h₁ hv₁ G).hom ≫ (ptSq σ.hom s₁ s₂ σ' w).stalkTr G := by
  have h0 := preimage_bot_opens σ
  have hsV : (s₂.stalkF Λ).map (cutWVSig σ hW hV G).hom ≫ (s₂.stalkF Λ).map (cutWVSig σ hW hV G).inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id]
    exact (s₂.stalkF Λ).map_id _
  have hs0 : (s₂.stalkF Λ).map (cutWVSig σ hW h0 G).inv ≫ (s₂.stalkF Λ).map (cutWVSig σ hW h0 G).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id]
    exact (s₂.stalkF Λ).map_id _
  have rQ : (cutQIso W V s₂ h₂ hv₂ ((pull σ.hom Λ).obj G)).hom ≫ (s₂.stalkF Λ).map (cutWVSig σ hW hV G).hom =
      (s₂.stalkF Λ).map (cutWVSig σ hW h0 G).hom ≫
        (s₂.stalkF Λ).map ((pull σ.hom Λ).map (cutWVQLe W (bot_le : (⊥ : X.Opens) ≤ V) G)) := by
    rw [cutQIso_hom, ← Functor.map_comp, ← Functor.map_comp, cutWVSig_cutWVQLe σ hW h0 hV bot_le G]
  have rT : (s₂.stalkF Λ).map (cutWVSig σ hW h0 G).hom ≫
      (s₂.stalkF Λ).map ((pull σ.hom Λ).map (cutTotal W ⊥ not_mem_bot_opens G)) =
        (cutTIso W s₂ h₂ ((pull σ.hom Λ).obj G)).hom := by
    rw [cutTIso_hom, ← Functor.map_comp, cutWVSig_cutTotal σ hW h0 not_mem_bot_opens G]
  rw [cutStk_hom, cutStk_hom]
  exact cutSig_gen _ _ (cutQIso W V s₁ h₁ hv₁ G).inv_hom_id _ _ _ _ _ _ _ _
    (cutQIso W V s₂ h₂ hv₂ ((pull σ.hom Λ).obj G)).hom_inv_id _ _ _ hsV _ _ hs0
    (stalkTr_natural (ptSq σ.hom s₁ s₂ σ' w) (cutWVQLe W (bot_le : (⊥ : X.Opens) ≤ V) G))
    (stalkTr_natural (ptSq σ.hom s₁ s₂ σ' w) (cutTotal W ⊥ not_mem_bot_opens G)) rQ rT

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

theorem kPt_mem_cutOpen {Y : Scheme.{u}} {S : Set Y} (hS : IsLocallyClosed S) {p : Spec (CommRingCat.of K) ⟶ Y}
    (hp : ptCtr p ∈ S) : (kPt p).center ∈ cutOpen S := by
  rw [center_kPt]
  exact mem_cutOpen hS hp

theorem kPt_nmem_cutCompl {Y : Scheme.{u}} {S : Set Y} {p : Spec (CommRingCat.of K) ⟶ Y} (hp : ptCtr p ∈ S) :
    (kPt p).center ∉ cutCompl S := by
  rw [center_kPt]
  exact fun h => h (subset_closure hp)

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

section Bij

/-- The composite of four isomorphisms carrying the `hcPtEquiv` component at `ptCtr p` to `hcCmp` at `p`. -/
def hcPsi (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P)) (p : Spec (CommRingCat.of K) ⟶ X)
    (hp : ptCtr p ∈ (S : Set X)) (hs : PtSep ((p ≫ c.j) ≫ c.i)) (F : EtSh Λ X) :
    stalk Λ F (ptCtr p) → ((kPt p).stalkF Λ).obj F := fun y =>
  (cutStk (cutOpen (S : Set X)) (cutCompl (S : Set X)) (kPt p) (kPt_mem_cutOpen (isLocallyClosed_finset c S hS) hp)
    (kPt_nmem_cutCompl hp) F).hom.hom ((extStk c (kPt p) (cut Λ (S : Set X) F)).inv.hom
      (((kPtStalkIso Λ ((p ≫ c.j) ≫ c.i) hs).hom.app ((c.ext Λ).obj (cut Λ (S : Set X) F))).hom
        ((extCutStalkIso c (isLocallyClosed_finset c S hS) F (ptCtr p) hp).inv.hom y)))

theorem hcPsi_bij (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P))
    (p : Spec (CommRingCat.of K) ⟶ X) (hp : ptCtr p ∈ (S : Set X)) (hs : PtSep ((p ≫ c.j) ≫ c.i))
    (F : EtSh Λ X) : Function.Bijective (hcPsi c S hS p hp hs F) :=
  (iso_bij (cutStk (cutOpen (S : Set X)) (cutCompl (S : Set X)) (kPt p)
    (kPt_mem_cutOpen (isLocallyClosed_finset c S hS) hp) (kPt_nmem_cutCompl hp) F)).comp
    ((iso_bij (extStk c (kPt p) (cut Λ (S : Set X) F)).symm).comp
      ((iso_bij ((kPtStalkIso Λ ((p ≫ c.j) ≫ c.i) hs).app ((c.ext Λ).obj (cut Λ (S : Set X) F)))).comp
        (iso_bij (extCutStalkIso c (isLocallyClosed_finset c S hS) F (ptCtr p) hp).symm)))

end Bij

end RamanujanPetersson.EtArithP

end

end


