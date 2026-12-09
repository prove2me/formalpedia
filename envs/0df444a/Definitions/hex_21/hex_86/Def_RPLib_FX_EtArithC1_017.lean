-- Prove2me | Definitions.hex_21.hex_86.Def_RPLib_FX_EtArithC1_017
-- name    : RPLib_FX_EtArithC1_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:50:14.093674+00:00
-- url     : https://prove2.me/theorems/2186d803-8b8c-5ea4-82f6-a21a1f40ae39
-- title:
--   Degree-0 compactly supported cohomology of lisse sheaves on punctured lines, library file 017
-- statement:
--   File 017 of the library for degree-0 compactly supported cohomology of lisse sheaves on punctured lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtCompact_RelVb`: S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections
--
--   **Formalization note.** One file of a library formalizing compactly supported étale cohomology of sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) on open subschemes $U$ of the projective line $\mathbb P^1_k$ over an algebraically closed field: the compactification `P1.cptOf j` ($U \subseteq \mathbb P^1_k \to \operatorname{Spec} k$), $H^n_c(U, G) = H^n(\mathbb P^1_k, j_! G)$, the comparison of $H^0_c$ with $H^0(\mathbb P^1_k, j_* G)$ and the boundary map to the points of $\mathbb P^1_k \setminus U$, and the description of $H^0$ of a lisse sheaf through the étale fundamental group, leading to `hc_zero_A1` ($H^0_c(\mathbb A^1_k, G) = 0$) and `hc_zero_U` ($H^0_c(U, G) = 0$ for $U = \mathbb A^1_K \setminus Z(g)$) for lisse $G$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_e1.hex_0b.Def_RPLib_FX_EtArithC1_005
import Definitions.hex_38.hex_6c.Def_RPLib_FX_EtArithC1_008
import Definitions.hex_58.hex_cb.Def_RPLib_FX_EtArithC1_010

/-!
# Degree-0 compactly supported cohomology of lisse sheaves on the affine line and on punctured lines, library file 017

Declarations of the formalization of H^0_c(U, G) = 0 for lisse étale sheaves G of Λ-modules on U = A^1
and on U = A^1 minus the zeros of a polynomial over an algebraically closed field, computed with the
compactification U ⊆ P^1 → Spec k: comparison of H^0_c with H^0(P^1, j_* G), the boundary map to the points
at infinity and the fundamental-group description of H^0 of a lisse sheaf (hc_zero_A1, hc_zero_U), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_SpNat`: S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtCompact_RelVb`: S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_SpNat =====
section

/-!
# S4-EtCompact, (c) T1: naturality of the specialization map `(j_* G)_s̄ → G_η̄`

For an open immersion `j : Spec A ⟶ P¹` and a closed point `s`, the isomorphism
`Inert.stalkEquivInert K j s G hG hs : (j_* G)_s̄ ≃ M^{I_s}` (and `GenTr.stalkEquivGen`) has as underlying map the
morphism **`spHom j s hs G : (j_* G)_s̄ ⟶ G_η̄`**, defined for every sheaf `G` (no lisse hypothesis):
transport along `p1Chart k s (p1Pt k s) = s`, `PushBC.stkBC`, the specialization `sheafFiber spEta`, `GenTr.genIso`.
* `paste4` (pasting four commutative squares); naturality of the pieces: `eqToHom_stalk_natural`, `resTrIso_natural`, `chainIso_natural`, `trIso_natural`,
  `genIso_natural`, `stkBC_natural`;
* **`spHom_natural`**: `(j_* φ)_s̄ ≫ spHom G' = spHom G ≫ φ_η̄`;
* `stalkEquivGen_val`, `stalkEquivInert_val` (both `rfl`) and **`spS_natural`** (elementwise, for lisse `G`, `G'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpNat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt

section Pt

end Pt

section Paste

end Paste

section Tr

end Tr

section Chain

end Chain

section Gen

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i] (Λ : Type) [CommRing Λ]

omit [IsDomain A0] [IsDomain A] in
/-- `trIso` is natural in the sheaf. -/
theorem trIso_natural (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    ((geomPtAt x0).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫ (trIso A0 A j' i Λ G' η h0 h1).hom =
      (trIso A0 A j' i Λ G η h0 h1).hom ≫ ((geomPtAt x1).stalkF Λ).map φ := by
  subst h0 h1
  exact chainIso_natural j' i Λ η φ

/-- **`genIso` is natural in the sheaf.** -/
theorem genIso_natural [Nonempty U'] {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    ((geomPtAt (GenBr.genPt A0)).stalkF Λ).map ((push j' Λ).map ((res i Λ).map φ)) ≫
        (genIso A0 A j' i Λ G').hom =
      (genIso A0 A j' i Λ G).hom ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ :=
  trIso_natural A0 A j' i Λ _ _ _ φ

end Gen

section BC

end BC

section P1

end P1

end RamanujanPetersson.EtCompact.SpNat

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **Naturality of `spHom'`** in the sheaf. -/
theorem spHom'_natural {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    ((geomPtAt s).stalkF Λ).map ((push j Λ).map φ) ≫ spHom' j s hs G' =
      spHom' j s hs G ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ := by
  have : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  have n1 := eqToHom_stalk_natural Λ ((push j Λ).map φ) (p1Chart_p1Pt k s).symm
  have n2 := resTrIso_inv_natural (p1Chart k s) (p1Pt k s) ((push j Λ).map φ)
  have n3 : ((geomPtAt (p1Pt k s)).stalkF Λ).map ((res (p1Chart k s) Λ).map ((push j Λ).map φ)) ≫
      ((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app G') =
      ((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app G) ≫
        ((geomPtAt (p1Pt k s)).stalkF Λ).map ((push (pullback.fst (p1Chart k s) j) Λ).map
          ((res (pullback.snd (p1Chart k s) j) Λ).map φ)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ ((pushResBC (p1Chart k s) j Λ).hom.naturality φ)
  have n4 : ((geomPtAt (p1Pt k s)).stalkF Λ).map
        ((push (pullback.fst (p1Chart k s) j) Λ).map ((res (pullback.snd (p1Chart k s) j) Λ).map φ)) ≫
      (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
        (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
          ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G')) =
      (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
        (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
          ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) ≫
        ((geomPtAt (GenBr.genPt (Polynomial k))).stalkF Λ).map
          ((push (pullback.fst (p1Chart k s) j) Λ).map ((res (pullback.snd (p1Chart k s) j) Λ).map φ)) :=
    (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).naturality
    ((push (pullback.fst (p1Chart k s) j) Λ).map ((res (pullback.snd (p1Chart k s) j) Λ).map φ))
  have n5 := genIso_natural (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ φ
  unfold spHom'
  exact paste5 n1.symm n2 n3 n4 n5

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtCompact_RelVb =====
section

/-!
# S4-EtCompact, O9c assembly A7b (RelVb): specialization of global sections

* `bdStk_g_apply`, `sp_unit`, **`sp_glob`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

/-- `sp_b ((unit_Λ)_b 1) = γ`. -/
theorem sp_unit (b : Bd j) :
    (spHom' j b.1 (bd_closed j b) ((res j Λ).obj (unitSh Λ (P1 k)))).hom
      ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1)) =
      (resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A))) := by
  rw [← SpOne.spOne (Λ := Λ) j b.1 (bd_closed j b)]
  exact (ModuleCat.inv_hom_apply (resTrIso j (genPt A) Λ (unitSh Λ (P1 k))) _).symm

/-- **A global section of `j_* G` specializes to its generic value**: `sp_b (θψ)_b 1 = ψ_η̄ γ`. -/
theorem sp_glob (ψ : (res j Λ).obj (unitSh Λ (P1 k)) ⟶ G) (b : Bd j) :
    (spHom' j b.1 (bd_closed j b) G).hom
      ((((geomPtAt b.1).stalkF Λ).map (((resAdj j Λ).homEquiv _ _) ψ)).hom (oneStalk Λ b.1)) =
      (((geomPtAt (genPt A)).stalkF Λ).map ψ).hom
        ((resTrIso j (genPt A) Λ (unitSh Λ (P1 k))).inv.hom (oneStalk Λ (j (genPt A)))) := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ← sp_unit j b]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ
    ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app (unitSh Λ (P1 k)))).hom (oneStalk Λ b.1)))
    (spHom'_natural j b.1 (bd_closed j b) ψ)

end RamanujanPetersson.EtCompact.RelDat

end

end


