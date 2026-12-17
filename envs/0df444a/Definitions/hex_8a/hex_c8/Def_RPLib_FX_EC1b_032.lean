-- Prove2me | Definitions.hex_8a.hex_c8.Def_RPLib_FX_EC1b_032
-- name    : RPLib_FX_EC1b_032
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:22:57.619627+00:00
-- url     : https://prove2.me/theorems/8ac84854-3f0c-59ef-bd35-5804cf1ccf69
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 032
-- statement:
--   File 032 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--   * `S4.Def_RP_EtArith_C1b_ResSq`: S4-EtArith-C1b, (O1) sub-target S3, step 3: **stalk transport in `resTrIso` form**
--   * `S4.Def_RP_EtArith_C1b_S2R`: S4-EtArith-C1b, (O1) sub-target S2 in `resTrIso`/`pushResBC` form
--   * `S4.Def_RP_EtArith_C1b_S3G`: S4-EtArith-C1b, (O1) sub-target S3 for a generic chart
--   * `S4.Def_RP_EtArith_C1b_ChTr`: S4-EtArith-C1b, (O1) sub-target S4a: stalk transport through `chainIso`
--   * `S4.Def_RP_EtArith_C1b_TrTr`: S4-EtArith-C1b, (O1) sub-target S4b: stalk transport through `trIso`
--   * `S4.Def_RP_EtArith_C1b_Fin`: S4-EtArith-C1b, (O1): S3 + S4b + Galois equivariance, for a generic chart
--   * `S4.Def_RP_EtArith_C1b_S4C`: S4-EtArith-C1b, (O1) S4b with the chart reading of `S` exported (input of S5)
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_ca.hex_82.Def_RPLib_FX_EC1b_003
import Definitions.hex_14.hex_ea.Def_RPLib_FX_EC1b_005
import Definitions.hex_56.hex_21.Def_RPLib_FX_EC1b_011
import Definitions.hex_3c.hex_d1.Def_RPLib_FX_EC1b_012
import Definitions.hex_f9.hex_8c.Def_RPLib_FX_EC1b_013

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 032

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
* `S4.Def_RP_EtArith_C1b_ResSq`: S4-EtArith-C1b, (O1) sub-target S3, step 3: **stalk transport in `resTrIso` form**
* `S4.Def_RP_EtArith_C1b_S2R`: S4-EtArith-C1b, (O1) sub-target S2 in `resTrIso`/`pushResBC` form
* `S4.Def_RP_EtArith_C1b_S3G`: S4-EtArith-C1b, (O1) sub-target S3 for a generic chart
* `S4.Def_RP_EtArith_C1b_ChTr`: S4-EtArith-C1b, (O1) sub-target S4a: stalk transport through `chainIso`
* `S4.Def_RP_EtArith_C1b_TrTr`: S4-EtArith-C1b, (O1) sub-target S4b: stalk transport through `trIso`
* `S4.Def_RP_EtArith_C1b_Fin`: S4-EtArith-C1b, (O1): S3 + S4b + Galois equivariance, for a generic chart
* `S4.Def_RP_EtArith_C1b_S4C`: S4-EtArith-C1b, (O1) S4b with the chart reading of `S` exported (input of S5)
-/

set_option autoImplicit false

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

/-- **(A1) Stalk transports commute with the base-change square `sqQ`.** -/
theorem stalkTr_sqQ {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) (t₁ : GeomPt X) (t₂ : GeomPt Xs)
    (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) (wX : t₂.pt ≫ ιX = σ ≫ t₁.pt)
    (Q : EtSh Λ Y) :
    (ptSq ιY (t₁.map h) (t₂.map h') (mapσ h h' σ) (sqPt_w w wX)).stalkTr Q ≫
      (pullStalkIso h' Λ t₂).inv.app ((pull ιY Λ).obj Q) ≫
        (t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app Q) =
    (pullStalkIso h Λ t₁).inv.app Q ≫ (ptSq ιX t₁ t₂ σ wX).stalkTr ((pull h Λ).obj Q) := by
  ext y
  obtain ⟨j, z, rfl⟩ := exists_germ (t₁.map h) Q.obj y
  have hL := (fibL ιX ιY h h' w t₂ j.1 (trPt (ptSq ιY (t₁.map h) (t₂.map h') (mapσ h h' σ) (sqPt_w w wX)) j.2)).trans
    (liftOf_trPt (ptSq ιY (t₁.map h) (t₂.map h') (mapσ h h' σ) (sqPt_w w wX)) j.1 j.2)
  have hR := fibR ιX h t₁ t₂ σ wX j.1 j.2
  exact ((congrArg (fun y => ((t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app Q)).hom
      (((pullStalkIso h' Λ t₂).inv.app ((pull ιY Λ).obj Q)).hom y))
      (stalkTr_germ (ptSq ιY (t₁.map h) (t₂.map h') (mapσ h h' σ) (sqPt_w w wX)) Q j.1 j.2 z)).trans
    ((congrArg (fun y => ((t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app Q)).hom y)
      (pullStalkIso_inv_germ h' t₂ ((pull ιY Λ).obj Q) ((etPull ιY).obj j.1) _ (pbSec ιY z))).trans
    ((stalkF_map_germ t₂ ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app Q) _ _ _).trans
    ((congrArg (fun y => (t₂.point.toPresheafFiber _ _ ((pull ιX Λ).obj ((pull h Λ).obj Q)).obj).hom y)
      ((congrArg (fun φ : (pull h' Λ).obj ((pull ιY Λ).obj Q) ⟶ (pull ιX Λ).obj ((pull h Λ).obj Q) =>
        (φ.hom.app (op ((etPull h').obj ((etPull ιY).obj j.1)))).hom (pbSec h' (pbSec ιY z)))
        (sqN_eq ιX ιY h h' w Q)).symm.trans (sqN_pbSec1 ιX ιY h h' w z))).trans
    ((germ_map t₂ ((pull ιX Λ).obj ((pull h Λ).obj Q)).obj _ _ _).trans
    ((congrArg (fun b => (t₂.point.toPresheafFiber _ b ((pull ιX Λ).obj ((pull h Λ).obj Q)).obj).hom
        (pbSec ιX (pbSec h z))) (fib2_ext ιX h t₂ j.1 (hL.trans hR.symm))).trans
    ((congrArg (fun y => ((ptSq ιX t₁ t₂ σ wX).stalkTr ((pull h Λ).obj Q)).hom y)
      (pullStalkIso_inv_germ h t₁ Q j.1 j.2 z)).trans
      (stalkTr_germ (ptSq ιX t₁ t₂ σ wX) ((pull h Λ).obj Q) ((etPull h).obj j.1) _ (pbSec h z))).symm))))))

end Sq

end RamanujanPetersson.EtArithP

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

variable {eP : P ⟶ P} {eA : A ⟶ A}
  {ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω)}

variable (Λ : Type u) [CommRing Λ]

/-- **(S3) Stalk transport in `resTrIso` form**: for `x ∈ Q_{c y}`, transport along `c1gSigO` on `P`, read
through `resTrIso⁻¹`, `pullIsoRes⁻¹` and `Mate.sqQ`, is the transport along `ℓ` on `A` of the same reading of `x`. -/
theorem c1g_resTr_stalkTr (hc : c ≫ eP = eA ≫ c) (wX : (geomPtAt y).pt ≫ eA = ℓ ≫ (geomPtAt y).pt)
    (Q : EtSh Λ P) (x : stalk Λ Q (c y)) :
    (((geomPtAt y).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eA eP c c hc).hom.app Q)).hom
        ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app ((pull eP Λ).obj Q))).hom
          ((EtCompact.GalTr.resTrIso c y Λ ((pull eP Λ).obj Q)).inv.hom
            (((ptSq eP (geomPtAt (c y)) (geomPtAt (c y)) (c1gSigO c y ℓ) (c1gSigO_w c y hc wX)).stalkTr Q).hom x))) =
      ((ptSq eA (geomPtAt y) (geomPtAt y) ℓ wX).stalkTr ((pull c Λ).obj Q)).hom
        ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app Q)).hom
          ((EtCompact.GalTr.resTrIso c y Λ Q).inv.hom x)) := by
  obtain ⟨x', rfl⟩ : ∃ x' : (((geomPtAt y).map c).stalkF Λ).obj Q,
      ((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).inv.app Q).hom x' = x :=
    ⟨((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).hom.app Q).hom x,
      c1g_iso_inv_hom_apply Λ ((ptIsoSheafFiber Λ (EtCompact.GPtIso.ptIso (EtCompact.GalTr.eO c y))).app Q) x⟩
  rw [← c1g_stalkTr_eO c y Λ hc wX Q x', c1g_pullIsoRes_resTrIso_inv, c1g_pullIsoRes_resTrIso_inv]
  exact congrArg (fun φ => φ.hom x') (stalkTr_sqQ (Λ := Λ) eA eP c c hc (geomPtAt y) (geomPtAt y) ℓ wX Q)
-- real mathematics assumed here: none

end ResSq

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_S2R =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S2 in `resTrIso`/`pushResBC` form

For an open immersion `c : V ⟶ P`, a map `j : U ⟶ P`, automorphisms `eP eU eV eB` compatible with the pullback square
of `c` and `j`, a point `y : V` and a lift `ℓ` of `eV` at `ȳ`: the stalk transport of `x ∈ (j_* G)_{c y}` along
`c1gSigO c y ℓ`, followed by the base change cell of `eU`, `resTrIso⁻¹` and `pushResBC`, is the transport along `ℓ`
of `bc(c, j)` of the `resTrIso⁻¹`-reading of `x`, followed by the base change cell of `eB`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

universe u

section S2R

variable (Λ : Type u) [CommRing Λ]
variable {P V : Scheme.{u}} (c : V ⟶ P) [IsOpenImmersion c] (y : V)

variable {U : Scheme.{u}} (j : U ⟶ P)

/-- **(S2) in `resTrIso`/`pushResBC` form.** -/
theorem c1g_s2_res (eP : P ⟶ P) (eU : U ⟶ U) (eV : V ⟶ V) (eB : pullback c j ⟶ pullback c j)
    (wU : j ≫ eP = eU ≫ j) (hc : c ≫ eP = eV ≫ c)
    (wB : pullback.fst c j ≫ eV = eB ≫ pullback.fst c j) (gB : pullback c j ⟶ U)
    (eB1 : gB = eB ≫ pullback.snd c j) (eB2 : gB = pullback.snd c j ≫ eU)
    {ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω)}
    (wX : (geomPtAt y).pt ≫ eV = ℓ ≫ (geomPtAt y).pt) (G : EtSh Λ U) (x : stalk Λ ((push j Λ).obj G) (c y)) :
    (((geomPtAt y).stalkF Λ).map ((EtCompact.PushBC.pushResBC c j Λ).hom.app ((pull eU Λ).obj G))).hom
        ((EtCompact.GalTr.resTrIso c y Λ ((push j Λ).obj ((pull eU Λ).obj G))).inv.hom
          ((((geomPtAt (c y)).stalkF Λ).map ((bcCell Λ eU eP j j wU).app G)).hom
            (((ptSq eP (geomPtAt (c y)) (geomPtAt (c y)) (c1gSigO c y ℓ) (c1gSigO_w c y hc wX)).stalkTr
              ((push j Λ).obj G)).hom x))) =
      (((geomPtAt y).stalkF Λ).map
          ((bcCell Λ eB eV (pullback.fst c j) (pullback.fst c j) wB).app ((pull (pullback.snd c j) Λ).obj G) ≫
            (push (pullback.fst c j) Λ).map
              ((pullCompIso' Λ eB (pullback.snd c j) gB eB1).inv.app G ≫
                (pullCompIso' Λ (pullback.snd c j) eU gB eB2).hom.app G ≫
                (pullIsoRes (pullback.snd c j) Λ).hom.app ((pull eU Λ).obj G)))).hom
        (((ptSq eV (geomPtAt y) (geomPtAt y) ℓ wX).stalkTr
            ((push (pullback.fst c j) Λ).obj ((pull (pullback.snd c j) Λ).obj G))).hom
          ((((geomPtAt y).stalkF Λ).map
              ((bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app G)).hom
            ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app ((push j Λ).obj G))).hom
              ((EtCompact.GalTr.resTrIso c y Λ ((push j Λ).obj G)).inv.hom x)))) := by
  have h3 := c1g_resTr_stalkTr c y Λ hc wX ((push j Λ).obj G) x
  have h3' : (((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app ((pull eP Λ).obj ((push j Λ).obj G)))).hom
      ((EtCompact.GalTr.resTrIso c y Λ ((pull eP Λ).obj ((push j Λ).obj G))).inv.hom
        (((ptSq eP (geomPtAt (c y)) (geomPtAt (c y)) (c1gSigO c y ℓ) (c1gSigO_w c y hc wX)).stalkTr
          ((push j Λ).obj G)).hom x)) =
      (((geomPtAt y).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eV eP c c hc).inv.app ((push j Λ).obj G))).hom
        (((ptSq eV (geomPtAt y) (geomPtAt y) ℓ wX).stalkTr ((pull c Λ).obj ((push j Λ).obj G))).hom
          ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app ((push j Λ).obj G))).hom
            ((EtCompact.GalTr.resTrIso c y Λ ((push j Λ).obj G)).inv.hom x))) := by
    rw [← h3]
    exact (c1g_iso_inv_hom_apply Λ (((geomPtAt y).stalkF Λ).mapIso
      ((Mate.sqQ (Λ := Λ) eV eP c c hc).app ((push j Λ).obj G))) _).symm
  have cube := c1g_bc_cube_gen Λ j c (pullback.fst c j) (pullback.snd c j) pullback.condition eP eU eV eB wU wB
    (c ≫ eP) hc rfl gB eB1 eB2 G
  have key : (Mate.sqQ (Λ := Λ) eV eP c c hc).inv.app ((push j Λ).obj G) ≫
      (pull c Λ).map ((bcCell Λ eU eP j j wU).app G) ≫
        (bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app ((pull eU Λ).obj G) ≫
          (push (pullback.fst c j) Λ).map ((pullIsoRes (pullback.snd c j) Λ).hom.app ((pull eU Λ).obj G)) =
      (pull eV Λ).map ((bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app G) ≫
        (bcCell Λ eB eV (pullback.fst c j) (pullback.fst c j) wB).app ((pull (pullback.snd c j) Λ).obj G) ≫
          (push (pullback.fst c j) Λ).map
            ((pullCompIso' Λ eB (pullback.snd c j) gB eB1).inv.app G ≫
              (pullCompIso' Λ (pullback.snd c j) eU gB eB2).hom.app G ≫
              (pullIsoRes (pullback.snd c j) Λ).hom.app ((pull eU Λ).obj G)) := by
    rw [c1g_sqQ_inv_pci]
    simp only [Functor.map_comp, Category.assoc] at cube ⊢
    rw [reassoc_of% cube]
  have nat := stalkTr_natural (m := ptSq eV (geomPtAt y) (geomPtAt y) ℓ wX)
    ((bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app G)
  calc _ = (((geomPtAt y).stalkF Λ).map
          ((push (pullback.fst c j) Λ).map ((pullIsoRes (pullback.snd c j) Λ).hom.app ((pull eU Λ).obj G)))).hom
        ((((geomPtAt y).stalkF Λ).map
          ((bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app ((pull eU Λ).obj G))).hom
        ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app ((push j Λ).obj ((pull eU Λ).obj G)))).hom
          ((EtCompact.GalTr.resTrIso c y Λ ((push j Λ).obj ((pull eU Λ).obj G))).inv.hom
          ((((geomPtAt (c y)).stalkF Λ).map ((bcCell Λ eU eP j j wU).app G)).hom
            (((ptSq eP (geomPtAt (c y)) (geomPtAt (c y)) (c1gSigO c y ℓ) (c1gSigO_w c y hc wX)).stalkTr
              ((push j Λ).obj G)).hom x))))) := by
        rw [EtPBC.C4.pushResBC_hom_eq, Functor.map_comp, Functor.map_comp]; rfl
    _ = (((geomPtAt y).stalkF Λ).map
          ((push (pullback.fst c j) Λ).map ((pullIsoRes (pullback.snd c j) Λ).hom.app ((pull eU Λ).obj G)))).hom
        ((((geomPtAt y).stalkF Λ).map
          ((bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app ((pull eU Λ).obj G))).hom
        ((((geomPtAt y).stalkF Λ).map ((pull c Λ).map ((bcCell Λ eU eP j j wU).app G))).hom
          ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app ((pull eP Λ).obj ((push j Λ).obj G)))).hom
            ((EtCompact.GalTr.resTrIso c y Λ ((pull eP Λ).obj ((push j Λ).obj G))).inv.hom
              (((ptSq eP (geomPtAt (c y)) (geomPtAt (c y)) (c1gSigO c y ℓ) (c1gSigO_w c y hc wX)).stalkTr
                ((push j Λ).obj G)).hom x))))) := by
        rw [c1g_resRead_nat]; rfl
    _ = (((geomPtAt y).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eV eP c c hc).inv.app ((push j Λ).obj G) ≫
          (pull c Λ).map ((bcCell Λ eU eP j j wU).app G) ≫
          (bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app ((pull eU Λ).obj G) ≫
          (push (pullback.fst c j) Λ).map ((pullIsoRes (pullback.snd c j) Λ).hom.app ((pull eU Λ).obj G)))).hom
        (((ptSq eV (geomPtAt y) (geomPtAt y) ℓ wX).stalkTr ((pull c Λ).obj ((push j Λ).obj G))).hom
          ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app ((push j Λ).obj G))).hom
            ((EtCompact.GalTr.resTrIso c y Λ ((push j Λ).obj G)).inv.hom x))) := by
        rw [h3', Functor.map_comp, Functor.map_comp, Functor.map_comp]; rfl
    _ = _ := by
        rw [key, Functor.map_comp ((geomPtAt y).stalkF Λ)
          ((pull eV Λ).map ((bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app G))]
        exact congrArg (fun v => (((geomPtAt y).stalkF Λ).map ((bcCell Λ eB eV (pullback.fst c j) (pullback.fst c j) wB).app ((pull (pullback.snd c j) Λ).obj G) ≫ (push (pullback.fst c j) Λ).map ((pullCompIso' Λ eB (pullback.snd c j) gB eB1).inv.app G ≫ (pullCompIso' Λ (pullback.snd c j) eU gB eB2).hom.app G ≫ (pullIsoRes (pullback.snd c j) Λ).hom.app ((pull eU Λ).obj G)))).hom v)
          (congrArg (fun ψ => ψ.hom ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app ((push j Λ).obj G))).hom ((EtCompact.GalTr.resTrIso c y Λ ((push j Λ).obj G)).inv.hom x))) nat)

end S2R

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_S3G =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S3 for a generic chart

`c1gSpC`: the body of `SpPr.spHom'` with the chart `p1Chart k s : A¹ ⟶ P¹` replaced by any open immersion
`c : Spec A0 ⟶ P` and a closed point `y` with `c y = s`; every object lives on `Spec A0`.
`c1g_s3G`: the twisted `c1gSpC` up to `genIso`, for a given twisted stabiliser `g` (hypothesis `hg`).
`c1g_spHom'_unfS`: `SpPr.spHom'` is `c1gSpC` at `p1Chart k s`, `p1Pt k s` (rfl).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial

section S3G

variable (k : Type) [Field k] [IsAlgClosed k] (Λ : Type) [CommRing Λ]
  (A0 : Type) [CommRing A0] [IsDomain A0] [Algebra k A0] [Algebra.FiniteType k A0]
  {A : Type} [CommRing A] [IsDomain A] {P : Scheme.{0}}
  (c : Spec (CommRingCat.of A0) ⟶ P) [IsOpenImmersion c]
  (j : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion j] [Nonempty (pullback c j : Scheme.{0})]
  (y : Spec (CommRingCat.of A0)) (hy : IsClosed ({y} : Set (Spec (CommRingCat.of A0))))

/-- **(S3, generic chart)** twisted `c1gSpC` up to `genIso`, for a given twisted stabiliser `g`. -/
theorem c1g_s3G (τA : A0 ≃+* A0)
    (S : SeparableClosure (genField A0) ≃+* SeparableClosure (genField A0))
    (hS : ∀ a : A0, S (EtArithB1.iotaG A0 a) = EtArithB1.iotaG A0 (τA a))
    (s : P) (hcs : c y = s)
    (eP : P ⟶ P) (eU : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A))
    (eB : pullback c j ⟶ pullback c j)
    (wU : j ≫ eP = eU ≫ j) (hc : c ≫ eP = (EtArithA.specAut τA).hom ≫ c)
    (wB : pullback.fst c j ≫ (EtArithA.specAut τA).hom = eB ≫ pullback.fst c j)
    (gB : pullback c j ⟶ Spec (CommRingCat.of A))
    (eB1 : gB = eB ≫ pullback.snd c j) (eB2 : gB = pullback.snd c j ≫ eU)
    (ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω))
    (wX : (geomPtAt y).pt ≫ (EtArithA.specAut τA).hom = ℓ ≫ (geomPtAt y).pt)
    (g : Gal (genPt A0))
    (hg : ∀ (F : EtSh Λ (Spec (CommRingCat.of A0))) (z : stalk Λ F y),
      (spMap k A0 y hy ((pull (EtArithA.specAut τA).hom Λ).obj F)).hom
          (((ptSq (EtArithA.specAut τA).hom (geomPtAt y) (geomPtAt y) ℓ wX).stalkTr F).hom z) =
        (c1gEinv A0 τA S hS Λ F).hom (galRep Λ F (genPt A0) g ((spMap k A0 y hy F).hom z))) :
    ∃ (σ : Spec (CommRingCat.of (geomPtAt s).Ω) ⟶ Spec (CommRingCat.of (geomPtAt s).Ω))
      (hσ : (geomPtAt s).pt ≫ eP = σ ≫ (geomPtAt s).pt),
      ∀ (G : EtSh Λ (Spec (CommRingCat.of A))) (x : stalk Λ ((push j Λ).obj G) s),
        (c1gSpC k Λ A0 c j y hy s hcs ((pull eU Λ).obj G)).hom
            ((((geomPtAt s).stalkF Λ).map ((bcCell Λ eU eP j j wU).app G)).hom
              (((ptSq eP (geomPtAt s) (geomPtAt s) σ hσ).stalkTr ((push j Λ).obj G)).hom x)) =
          (GenTr.genIso A0 A (pullback.fst c j) (pullback.snd c j) Λ ((pull eU Λ).obj G)).hom.hom
            ((((geomPtAt (genPt A0)).stalkF Λ).map
              ((bcCell Λ eB (EtArithA.specAut τA).hom (pullback.fst c j) (pullback.fst c j) wB).app
                  ((pull (pullback.snd c j) Λ).obj G) ≫
                (push (pullback.fst c j) Λ).map
                  ((pullCompIso' Λ eB (pullback.snd c j) gB eB1).inv.app G ≫
                    (pullCompIso' Λ (pullback.snd c j) eU gB eB2).hom.app G ≫
                    (pullIsoRes (pullback.snd c j) Λ).hom.app ((pull eU Λ).obj G)))).hom
              ((c1gEinv A0 τA S hS Λ ((push (pullback.fst c j) Λ).obj ((pull (pullback.snd c j) Λ).obj G))).hom
                (galRep Λ ((push (pullback.fst c j) Λ).obj ((pull (pullback.snd c j) Λ).obj G)) (genPt A0) g
                  ((spMap k A0 y hy ((push (pullback.fst c j) Λ).obj ((pull (pullback.snd c j) Λ).obj G))).hom
                    ((((geomPtAt y).stalkF Λ).map
                        ((bcCell Λ (pullback.snd c j) c j (pullback.fst c j) pullback.condition).app G)).hom
                      ((((geomPtAt y).stalkF Λ).map ((pullIsoRes c Λ).inv.app ((push j Λ).obj G))).hom
                        ((GalTr.resTrIso c y Λ ((push j Λ).obj G)).inv.hom
                          ((eqToHom (congrArg (stalk Λ ((push j Λ).obj G)) hcs.symm)).hom x)))))))) := by
  subst hcs
  refine ⟨c1gSigO c y ℓ, c1gSigO_w c y hc wX, fun G x => ?_⟩
  rw [c1gSpC_apply, c1g_s2_res Λ c y j eP eU (EtArithA.specAut τA).hom eB wU hc wB gB eB1 eB2 wX G x,
    spMap_natural_apply]
  erw [hg]
  rfl

end S3G

section Bridge

end Bridge

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_ChTr =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S4a: stalk transport through `chainIso`

Open immersions `j' : B ⟶ X`, `i : B ⟶ Y`, automorphisms `eB eX eY` with `j' ≫ eX = eB ≫ j'`,
`i ≫ eY = eB ≫ i`, a point `η : B` and a lift `ℓ` of `eB` at `η̄`. `c1g_chain_tr`: `chainIso` carries the transport
along `c1gSigO j' η ℓ` (followed by the base change cell `Ψ`) to the transport along `c1gSigO i η ℓ`.
`c1g_chain_key`: the morphism identity behind it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

universe u

section ChTr

variable (Λ : Type u) [CommRing Λ]

variable {X Y B : Scheme.{u}} (j' : B ⟶ X) [IsOpenImmersion j'] (i : B ⟶ Y) [IsOpenImmersion i]

/-- **(S4a) stalk transport through `chainIso`** (morphism form). -/
theorem c1g_chain_tr_mor (eB : B ⟶ B) (eX : X ⟶ X) (eY : Y ⟶ Y) (wj : j' ≫ eX = eB ≫ j') (hci : i ≫ eY = eB ≫ i)
    (η : B) {ℓ : Spec (CommRingCat.of (geomPtAt η).Ω) ⟶ Spec (CommRingCat.of (geomPtAt η).Ω)}
    (wX : (geomPtAt η).pt ≫ eB = ℓ ≫ (geomPtAt η).pt) (G : EtSh Λ Y) :
    (ptSq eX (geomPtAt (j' η)) (geomPtAt (j' η)) (c1gSigO j' η ℓ) (c1gSigO_w j' η wj wX)).stalkTr ((push j' Λ).obj ((pull i Λ).obj G)) ≫ ((geomPtAt (j' η)).stalkF Λ).map ((bcCell Λ eB eX j' j' wj).app ((pull i Λ).obj G) ≫ (push j' Λ).map ((pullCompIso' Λ eB i (i ≫ eY) hci).inv.app G ≫ (pullCompIso' Λ i eY (i ≫ eY) rfl).hom.app G ≫
      (pullIsoRes i Λ).hom.app ((pull eY Λ).obj G))) ≫
        (EtCompact.GenTr.chainIso j' i Λ ((pull eY Λ).obj G) η).hom =
      ((geomPtAt (j' η)).stalkF Λ).map ((push j' Λ).map ((pullIsoRes i Λ).hom.app G)) ≫
        (EtCompact.GenTr.chainIso j' i Λ G η).hom ≫ (ptSq eY (geomPtAt (i η)) (geomPtAt (i η)) (c1gSigO i η ℓ) (c1gSigO_w i η hci wX)).stalkTr G := by
  have h1 : (ptSq eX (geomPtAt (j' η)) (geomPtAt (j' η)) (c1gSigO j' η ℓ) (c1gSigO_w j' η wj wX)).stalkTr ((push j' Λ).obj ((pull i Λ).obj G)) ≫ (EtCompact.GalTr.resTrIso j' η Λ ((pull eX Λ).obj ((push j' Λ).obj ((pull i Λ).obj G)))).inv ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes j' Λ).inv.app ((pull eX Λ).obj ((push j' Λ).obj ((pull i Λ).obj G)))) ≫
      ((geomPtAt η).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eB eX j' j' wj).hom.app ((push j' Λ).obj ((pull i Λ).obj G))) =
      (EtCompact.GalTr.resTrIso j' η Λ ((push j' Λ).obj ((pull i Λ).obj G))).inv ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes j' Λ).inv.app ((push j' Λ).obj ((pull i Λ).obj G))) ≫ (ptSq eB (geomPtAt η) (geomPtAt η) ℓ wX).stalkTr ((pull j' Λ).obj ((push j' Λ).obj ((pull i Λ).obj G))) :=
    ModuleCat.hom_ext (LinearMap.ext fun x => c1g_resTr_stalkTr j' η Λ wj wX ((push j' Λ).obj ((pull i Λ).obj G)) x)
  have h1' : (ptSq eX (geomPtAt (j' η)) (geomPtAt (j' η)) (c1gSigO j' η ℓ) (c1gSigO_w j' η wj wX)).stalkTr ((push j' Λ).obj ((pull i Λ).obj G)) ≫ (EtCompact.GalTr.resTrIso j' η Λ ((pull eX Λ).obj ((push j' Λ).obj ((pull i Λ).obj G)))).inv =
      ((EtCompact.GalTr.resTrIso j' η Λ ((push j' Λ).obj ((pull i Λ).obj G))).inv ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes j' Λ).inv.app ((push j' Λ).obj ((pull i Λ).obj G))) ≫ (ptSq eB (geomPtAt η) (geomPtAt η) ℓ wX).stalkTr ((pull j' Λ).obj ((push j' Λ).obj ((pull i Λ).obj G)))) ≫
        (((geomPtAt η).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eB eX j' j' wj).inv.app ((push j' Λ).obj ((pull i Λ).obj G))) ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes j' Λ).hom.app ((pull eX Λ).obj ((push j' Λ).obj ((pull i Λ).obj G))))) :=
    (Iso.eq_comp_inv (((geomPtAt η).stalkF Λ).mapIso ((pullIsoRes j' Λ).app ((pull eX Λ).obj ((push j' Λ).obj ((pull i Λ).obj G)))).symm ≪≫ ((geomPtAt η).stalkF Λ).mapIso ((Mate.sqQ (Λ := Λ) eB eX j' j' wj).app ((push j' Λ).obj ((pull i Λ).obj G))))).2
      (by rw [Category.assoc]; exact h1)
  have h2 : (ptSq eY (geomPtAt (i η)) (geomPtAt (i η)) (c1gSigO i η ℓ) (c1gSigO_w i η hci wX)).stalkTr G ≫ (EtCompact.GalTr.resTrIso i η Λ ((pull eY Λ).obj G)).inv ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes i Λ).inv.app ((pull eY Λ).obj G)) ≫
      ((geomPtAt η).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eB eY i i hci).hom.app G) =
      (EtCompact.GalTr.resTrIso i η Λ G).inv ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes i Λ).inv.app G) ≫ (ptSq eB (geomPtAt η) (geomPtAt η) ℓ wX).stalkTr ((pull i Λ).obj G) :=
    ModuleCat.hom_ext (LinearMap.ext fun x => c1g_resTr_stalkTr i η Λ hci wX G x)
  have h2a : (ptSq eY (geomPtAt (i η)) (geomPtAt (i η)) (c1gSigO i η ℓ) (c1gSigO_w i η hci wX)).stalkTr G =
      ((EtCompact.GalTr.resTrIso i η Λ G).inv ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes i Λ).inv.app G) ≫ (ptSq eB (geomPtAt η) (geomPtAt η) ℓ wX).stalkTr ((pull i Λ).obj G)) ≫
        (((geomPtAt η).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eB eY i i hci).inv.app G) ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes i Λ).hom.app ((pull eY Λ).obj G)) ≫ (EtCompact.GalTr.resTrIso i η Λ ((pull eY Λ).obj G)).hom) :=
    (Iso.eq_comp_inv ((EtCompact.GalTr.resTrIso i η Λ ((pull eY Λ).obj G)).symm ≪≫ ((geomPtAt η).stalkF Λ).mapIso ((pullIsoRes i Λ).app ((pull eY Λ).obj G)).symm ≪≫
      ((geomPtAt η).stalkF Λ).mapIso ((Mate.sqQ (Λ := Λ) eB eY i i hci).app G))).2 h2
  have h2' : (EtCompact.GalTr.resTrIso i η Λ G).hom ≫ (ptSq eY (geomPtAt (i η)) (geomPtAt (i η)) (c1gSigO i η ℓ) (c1gSigO_w i η hci wX)).stalkTr G =
      ((geomPtAt η).stalkF Λ).map ((pullIsoRes i Λ).inv.app G) ≫ (ptSq eB (geomPtAt η) (geomPtAt η) ℓ wX).stalkTr ((pull i Λ).obj G) ≫ ((geomPtAt η).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eB eY i i hci).inv.app G) ≫
        ((geomPtAt η).stalkF Λ).map ((pullIsoRes i Λ).hom.app ((pull eY Λ).obj G)) ≫ (EtCompact.GalTr.resTrIso i η Λ ((pull eY Λ).obj G)).hom := by
    rw [h2a]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hk : ((geomPtAt η).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eB eX j' j' wj).inv.app ((push j' Λ).obj ((pull i Λ).obj G))) ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes j' Λ).hom.app ((pull eX Λ).obj ((push j' Λ).obj ((pull i Λ).obj G)))) ≫
      ((geomPtAt η).stalkF Λ).map ((res j' Λ).map ((bcCell Λ eB eX j' j' wj).app ((pull i Λ).obj G) ≫ (push j' Λ).map ((pullCompIso' Λ eB i (i ≫ eY) hci).inv.app G ≫ (pullCompIso' Λ i eY (i ≫ eY) rfl).hom.app G ≫
      (pullIsoRes i Λ).hom.app ((pull eY Λ).obj G)))) ≫ ((geomPtAt η).stalkF Λ).map ((resAdj j' Λ).counit.app ((res i Λ).obj ((pull eY Λ).obj G))) =
      ((geomPtAt η).stalkF Λ).map ((pull eB Λ).map ((pullAdj j' Λ).counit.app ((pull i Λ).obj G))) ≫ ((geomPtAt η).stalkF Λ).map ((Mate.sqQ (Λ := Λ) eB eY i i hci).inv.app G) ≫
        ((geomPtAt η).stalkF Λ).map ((pullIsoRes i Λ).hom.app ((pull eY Λ).obj G)) := by
    simp only [← Functor.map_comp]
    rw [c1g_chain_key Λ j' i eB eX eY wj hci G]
  have hk2 : ((geomPtAt η).stalkF Λ).map ((res j' Λ).map ((push j' Λ).map ((pullIsoRes i Λ).hom.app G))) ≫
      ((geomPtAt η).stalkF Λ).map ((resAdj j' Λ).counit.app ((res i Λ).obj G)) ≫ ((geomPtAt η).stalkF Λ).map ((pullIsoRes i Λ).inv.app G) =
      ((geomPtAt η).stalkF Λ).map ((pullIsoRes j' Λ).inv.app ((push j' Λ).obj ((pull i Λ).obj G))) ≫ ((geomPtAt η).stalkF Λ).map ((pullAdj j' Λ).counit.app ((pull i Λ).obj G)) := by
    simp only [← Functor.map_comp]
    rw [reassoc_of% (c1g_chain_key2 Λ j' i G), Iso.hom_inv_id_app, Category.comp_id]
  have hnat := stalkTr_natural (m := ptSq eB (geomPtAt η) (geomPtAt η) ℓ wX)
    ((pullAdj j' Λ).counit.app ((pull i Λ).obj G))
  rw [EtCompact.GenTr.chainIso_hom, EtCompact.GenTr.chainIso_hom, reassoc_of% (EtCompact.SpPr.resTrIso_inv_natural j' η ((bcCell Λ eB eX j' j' wj).app ((pull i Λ).obj G) ≫ (push j' Λ).map ((pullCompIso' Λ eB i (i ≫ eY) hci).inv.app G ≫ (pullCompIso' Λ i eY (i ≫ eY) rfl).hom.app G ≫
      (pullIsoRes i Λ).hom.app ((pull eY Λ).obj G)))),
    reassoc_of% h1']
  simp only [Category.assoc]
  rw [h2', reassoc_of% (EtCompact.SpPr.resTrIso_inv_natural j' η ((push j' Λ).map ((pullIsoRes i Λ).hom.app G)))]
  rw [reassoc_of% hk, reassoc_of% hk2]
  erw [reassoc_of% hnat]

end ChTr

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_TrTr =====
section

/-!
# S4-EtArith-C1b, (O1) sub-target S4b: stalk transport through `trIso`

`c1g_trIso_tr`: `c1g_chain_tr_mor` moved to arbitrary points `x0 = j' η`, `x1 = i η` (as `GenTr.trIso`), for
lifts `σ0`, `σ1` that agree (up to `HEq`) with `c1gSigO j' η ℓ`, `c1gSigO i η ℓ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP

section TrTr

variable (A0 A : Type) [CommRing A0] [CommRing A] {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0))
  [IsOpenImmersion j'] (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i] (Λ : Type) [CommRing Λ]

/-- **(S4b)** transport through `trIso`. -/
theorem c1g_trIso_tr (eB : U' ⟶ U') (eX : Spec (CommRingCat.of A0) ⟶ Spec (CommRingCat.of A0))
    (eY : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A)) (wj : j' ≫ eX = eB ≫ j') (hci : i ≫ eY = eB ≫ i)
    (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0) (h1 : i η = x1)
    {ℓ : Spec (CommRingCat.of (geomPtAt η).Ω) ⟶ Spec (CommRingCat.of (geomPtAt η).Ω)}
    (wX : (geomPtAt η).pt ≫ eB = ℓ ≫ (geomPtAt η).pt)
    (σ0 : Spec (CommRingCat.of (geomPtAt x0).Ω) ⟶ Spec (CommRingCat.of (geomPtAt x0).Ω))
    (hσ0 : (geomPtAt x0).pt ≫ eX = σ0 ≫ (geomPtAt x0).pt)
    (σ1 : Spec (CommRingCat.of (geomPtAt x1).Ω) ⟶ Spec (CommRingCat.of (geomPtAt x1).Ω))
    (hσ1 : (geomPtAt x1).pt ≫ eY = σ1 ≫ (geomPtAt x1).pt)
    (H0 : HEq σ0 (c1gSigO j' η ℓ)) (H1 : HEq σ1 (c1gSigO i η ℓ)) (G : EtSh Λ (Spec (CommRingCat.of A))) :
    (ptSq eX (geomPtAt x0) (geomPtAt x0) σ0 hσ0).stalkTr ((push j' Λ).obj ((pull i Λ).obj G)) ≫
        ((geomPtAt x0).stalkF Λ).map ((bcCell Λ eB eX j' j' wj).app ((pull i Λ).obj G) ≫
          (push j' Λ).map ((pullCompIso' Λ eB i (i ≫ eY) hci).inv.app G ≫ (pullCompIso' Λ i eY (i ≫ eY) rfl).hom.app G ≫
            (pullIsoRes i Λ).hom.app ((pull eY Λ).obj G))) ≫
        (EtCompact.GenTr.trIso A0 A j' i Λ ((pull eY Λ).obj G) η h0 h1).hom =
      ((geomPtAt x0).stalkF Λ).map ((push j' Λ).map ((pullIsoRes i Λ).hom.app G)) ≫
        (EtCompact.GenTr.trIso A0 A j' i Λ G η h0 h1).hom ≫
          (ptSq eY (geomPtAt x1) (geomPtAt x1) σ1 hσ1).stalkTr G := by
  subst h0 h1
  cases eq_of_heq H0
  cases eq_of_heq H1
  exact c1g_chain_tr_mor Λ j' i eB eX eY wj hci η wX G

end TrTr

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Fin =====
section

/-!
# S4-EtArith-C1b, (O1): S3 + S4b + Galois equivariance, for a generic chart

`c1g_finG`: for a chart `c : Spec A0 ⟶ P`, a closed point `y`, `c y = s`, `S` satisfying the S4b identity (`h4`,
the conclusion of `c1g_s4b` at `j' = pullback.fst c j`, `i = pullback.snd c j`) and a twisted stabiliser `g`
(`hg`, the conclusion of `c1g_sp_tr_of`), there is a lift `σ` of `eP` at `s̄` with
`eG (c1gSpC_{σA^* G} (bc (tr_σ x))) = genGal g · c1gSpC_G x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial

section Fin

variable (k : Type) [Field k] [IsAlgClosed k] (Λ : Type) [CommRing Λ]
  (A0 : Type) [CommRing A0] [IsDomain A0] [Algebra k A0] [Algebra.FiniteType k A0]
  {A : Type} [CommRing A] [IsDomain A] {P : Scheme.{0}}
  (c : Spec (CommRingCat.of A0) ⟶ P) [IsOpenImmersion c]
  (j : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion j] [Nonempty (pullback c j : Scheme.{0})]
  (y : Spec (CommRingCat.of A0)) (hy : IsClosed ({y} : Set (Spec (CommRingCat.of A0))))

/-- **S3 + S4b + Galois equivariance (generic chart).** -/
theorem c1g_finG (τ0 : A0 ≃+* A0) (τA : A ≃+* A)
    (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (sK : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
    (hs : ∀ a : K, sK (algebraMap K (maxUnram A K) a) = algebraMap K (maxUnram A K) (τK a))
    (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
    (S : SeparableClosure (genField A0) ≃+* SeparableClosure (genField A0))
    (hS : ∀ a : A0, S (EtArithB1.iotaG A0 a) = EtArithB1.iotaG A0 (τ0 a))
    (s : P) (hcs : c y = s) (eP : P ⟶ P) (eB : pullback c j ⟶ pullback c j)
    (wU : j ≫ eP = (EtArithA.specAut τA).hom ≫ j) (hc : c ≫ eP = (EtArithA.specAut τ0).hom ≫ c)
    (wB : pullback.fst c j ≫ (EtArithA.specAut τ0).hom = eB ≫ pullback.fst c j)
    (hci : pullback.snd c j ≫ (EtArithA.specAut τA).hom = eB ≫ pullback.snd c j)
    (ℓ : Spec (CommRingCat.of (geomPtAt y).Ω) ⟶ Spec (CommRingCat.of (geomPtAt y).Ω))
    (wX : (geomPtAt y).pt ≫ (EtArithA.specAut τ0).hom = ℓ ≫ (geomPtAt y).pt)
    (g : Gal (genPt A0))
    (hg : ∀ (F : EtSh Λ (Spec (CommRingCat.of A0))) (z : stalk Λ F y),
      (spMap k A0 y hy ((pull (EtArithA.specAut τ0).hom Λ).obj F)).hom
          (((ptSq (EtArithA.specAut τ0).hom (geomPtAt y) (geomPtAt y) ℓ wX).stalkTr F).hom z) =
        (c1gEinv A0 τ0 S hS Λ F).hom (galRep Λ F (genPt A0) g ((spMap k A0 y hy F).hom z)))
    (h4 : ∀ (G : EtSh Λ (Spec (CommRingCat.of A)))
        (m : stalk Λ ((push (pullback.fst c j) Λ).obj ((pull (pullback.snd c j) Λ).obj G)) (genPt A0)),
      (EtArithB1.eG A K τA sK τK hs hτ Λ G).hom.hom
          ((GenTr.genIso A0 A (pullback.fst c j) (pullback.snd c j) Λ ((pull (EtArithA.specAut τA).hom Λ).obj G)).hom.hom
            ((((geomPtAt (genPt A0)).stalkF Λ).map
              ((bcCell Λ eB (EtArithA.specAut τ0).hom (pullback.fst c j) (pullback.fst c j) wB).app
                  ((pull (pullback.snd c j) Λ).obj G) ≫
                (push (pullback.fst c j) Λ).map
                  ((pullCompIso' Λ eB (pullback.snd c j) (pullback.snd c j ≫ (EtArithA.specAut τA).hom) hci).inv.app G ≫
                  (pullCompIso' Λ (pullback.snd c j) (EtArithA.specAut τA).hom
                    (pullback.snd c j ≫ (EtArithA.specAut τA).hom) rfl).hom.app G ≫
                  (pullIsoRes (pullback.snd c j) Λ).hom.app ((pull (EtArithA.specAut τA).hom Λ).obj G)))).hom
              ((c1gEinv A0 τ0 S hS Λ ((push (pullback.fst c j) Λ).obj ((pull (pullback.snd c j) Λ).obj G))).hom m))) =
        (GenTr.genIso A0 A (pullback.fst c j) (pullback.snd c j) Λ G).hom.hom
          ((((geomPtAt (genPt A0)).stalkF Λ).map
            ((push (pullback.fst c j) Λ).map ((pullIsoRes (pullback.snd c j) Λ).hom.app G))).hom m)) :
    ∃ (σ : Spec (CommRingCat.of (geomPtAt s).Ω) ⟶ Spec (CommRingCat.of (geomPtAt s).Ω))
      (hσ : (geomPtAt s).pt ≫ eP = σ ≫ (geomPtAt s).pt),
      ∀ (G : EtSh Λ (Spec (CommRingCat.of A))) (x : stalk Λ ((push j Λ).obj G) s),
        (EtArithB1.eG A K τA sK τK hs hτ Λ G).hom.hom
          ((c1gSpC k Λ A0 c j y hy s hcs ((pull (EtArithA.specAut τA).hom Λ).obj G)).hom
            ((((geomPtAt s).stalkF Λ).map ((bcCell Λ (EtArithA.specAut τA).hom eP j j wU).app G)).hom
              (((ptSq eP (geomPtAt s) (geomPtAt s) σ hσ).stalkTr ((push j Λ).obj G)).hom x))) =
          galRep Λ G (genPt A) (GenTr.genGal A0 A (pullback.fst c j) (pullback.snd c j) g)
            ((c1gSpC k Λ A0 c j y hy s hcs G).hom x) := by
  subst hcs
  obtain ⟨σ, hσ, h3⟩ := c1g_s3G k Λ A0 c j y hy τ0 S hS (c y) rfl eP (EtArithA.specAut τA).hom eB wU hc wB
    (pullback.snd c j ≫ (EtArithA.specAut τA).hom) hci rfl ℓ wX g hg
  refine ⟨σ, hσ, fun G x => ?_⟩
  rw [h3, h4, c1gSpC_apply, ← GenTr.genIso_galRep, EtPBC.C4.pushResBC_hom_eq]
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [spMap_natural_apply k A0 y hy ((push (pullback.fst c j) Λ).map ((pullIsoRes (pullback.snd c j) Λ).hom.app G)),
    ← c1g_galRep_map]
  rfl

end Fin

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_S4C =====
section

/-!
# S4-EtArith-C1b, (O1) S4b with the chart reading of `S` exported (input of S5)

`c1g_s4bC`: `c1g_s4b`, and moreover `S` and `sLift` are the two chart readings (`c1gSigO` along `j'` and `i`) of
one lift `ℓ` of `eB` at the generic point `η` of `U'` (the property S5 uses).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1

section S4C

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A] {U' : Scheme.{0}}
  (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j'] (i : U' ⟶ Spec (CommRingCat.of A))
  [IsOpenImmersion i] (Λ : Type) [CommRing Λ]

/-- **(S4b instance, `S` characterized)** `c1g_s4b` plus the chart reading of `S`. -/
theorem c1g_s4bC [Nonempty U'] (τ0 : A0 ≃+* A0) (τA : A ≃+* A) (eB : U' ⟶ U')
    (wj : j' ≫ (EtArithA.specAut τ0).hom = eB ≫ j') (hci : i ≫ (EtArithA.specAut τA).hom = eB ≫ i)
    (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
    (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
    (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) :
    ∃ (S : SeparableClosure (genField A0) ≃+* SeparableClosure (genField A0))
      (hS : ∀ a : A0, S (iotaG A0 a) = iotaG A0 (τ0 a)),
      (∃ (ℓ : Spec (CommRingCat.of (geomPtAt (EtCompact.GenTr.genEta A0 A j' i)).Ω) ⟶
          Spec (CommRingCat.of (geomPtAt (EtCompact.GenTr.genEta A0 A j' i)).Ω))
        (_ : (geomPtAt (EtCompact.GenTr.genEta A0 A j' i)).pt ≫ eB = ℓ ≫ (geomPtAt (EtCompact.GenTr.genEta A0 A j' i)).pt),
        HEq (c1gSigSp A (sLift A K s τK hs)) (c1gSigO i (EtCompact.GenTr.genEta A0 A j' i) ℓ) ∧
          HEq (c1gSigSp A0 S) (c1gSigO j' (EtCompact.GenTr.genEta A0 A j' i) ℓ)) ∧
      ∀ (G : EtSh Λ (Spec (CommRingCat.of A))) (m : stalk Λ ((push j' Λ).obj ((pull i Λ).obj G)) (genPt A0)),
        (eG A K τA s τK hs hτ Λ G).hom.hom
          ((EtCompact.GenTr.genIso A0 A j' i Λ ((pull (EtArithA.specAut τA).hom Λ).obj G)).hom.hom
            ((((geomPtAt (genPt A0)).stalkF Λ).map
              ((bcCell Λ eB (EtArithA.specAut τ0).hom j' j' wj).app ((pull i Λ).obj G) ≫
                (push j' Λ).map ((pullCompIso' Λ eB i (i ≫ (EtArithA.specAut τA).hom) hci).inv.app G ≫
                  (pullCompIso' Λ i (EtArithA.specAut τA).hom (i ≫ (EtArithA.specAut τA).hom) rfl).hom.app G ≫
                  (pullIsoRes i Λ).hom.app ((pull (EtArithA.specAut τA).hom Λ).obj G)))).hom
              ((c1gEinv A0 τ0 S hS Λ ((push j' Λ).obj ((pull i Λ).obj G))).hom m))) =
        (EtCompact.GenTr.genIso A0 A j' i Λ G).hom.hom
          ((((geomPtAt (genPt A0)).stalkF Λ).map ((push j' Λ).map ((pullIsoRes i Λ).hom.app G))).hom m) := by
  have hσ1 : (geomPtAt (genPt A)).pt ≫ (EtArithA.specAut τA).hom =
      c1gSigSp A (sLift A K s τK hs) ≫ (geomPtAt (genPt A)).pt :=
    (c1g_sigSp_comp A τA (sLift A K s τK hs) (sLift_iotaG A K τA s τK hs hτ)).symm
  obtain ⟨ℓ, wX, H1, hIℓ⟩ := c1g_lift_at i (EtCompact.GenTr.genEta A0 A j' i) hci
    (EtCompact.GenTr.genEta_snd A0 A j' i) (c1gSigSp A (sLift A K s τK hs)) hσ1 (c1g_sigSp_isIso A _)
  obtain ⟨σ0, hσ0, H0, hI0⟩ := c1g_sig_at j' (EtCompact.GenTr.genEta A0 A j' i) wj
    (EtCompact.GenTr.genEta_fst A0 A j' i) wX hIℓ
  obtain ⟨S, hS, hSe⟩ := @c1g_S_of_lift A0 _ _ τ0 σ0 hI0 hσ0
  have key := c1g_trIso_tr A0 A j' i Λ eB (EtArithA.specAut τ0).hom (EtArithA.specAut τA).hom wj hci
    (EtCompact.GenTr.genEta A0 A j' i) (EtCompact.GenTr.genEta_fst A0 A j' i)
    (EtCompact.GenTr.genEta_snd A0 A j' i) wX σ0 hσ0 (c1gSigSp A (sLift A K s τK hs)) hσ1 H0 H1
  subst hSe
  refine ⟨S, hS, ⟨ℓ, wX, H1, H0⟩, fun G m => ?_⟩
  have h1 : c1gEinv A0 τ0 S hS Λ ((push j' Λ).obj ((pull i Λ).obj G)) =
      (ptSq (EtArithA.specAut τ0).hom (geomPtAt (genPt A0)) (geomPtAt (genPt A0)) (c1gSigSp A0 S) hσ0).stalkTr
        ((push j' Λ).obj ((pull i Λ).obj G)) := rfl
  have h2 : (ptSq (EtArithA.specAut τA).hom (geomPtAt (genPt A)) (geomPtAt (genPt A))
      (c1gSigSp A (sLift A K s τK hs)) hσ1).stalkTr G =
      c1gEinv A τA (sLift A K s τK hs) (sLift_iotaG A K τA s τK hs hτ) Λ G := rfl
  rw [c1g_einv_sLift (K := K) (s := s) (τK := τK) (hs := hs) (hτ := hτ) (G := G)] at h2
  have e := congrArg (fun φ => ModuleCat.Hom.hom φ m) (key G)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [h2] at e
  rw [h1]
  show (eG A K τA s τK hs hτ Λ G).hom.hom
      ((EtCompact.GenTr.trIso A0 A j' i Λ ((pull (EtArithA.specAut τA).hom Λ).obj G)
        (EtCompact.GenTr.genEta A0 A j' i) (EtCompact.GenTr.genEta_fst A0 A j' i)
        (EtCompact.GenTr.genEta_snd A0 A j' i)).hom.hom _) = _
  rw [e, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
  rfl

end S4C

end RamanujanPetersson.Degeneration

end


end


