-- Prove2me | Definitions.hex_95.hex_67.Def_RPLib_FX_EC1b_001
-- name    : RPLib_FX_EC1b_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:18:43.018543+00:00
-- url     : https://prove2.me/theorems/9567258d-99e5-5893-ad49-839ba213675c
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 001
-- statement:
--   File 001 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_RelIso3`: S4-EtCompact, O9c assembly A7h (RelIso3): `H¹_c(U, G) ≃ H1c`
--   * `S4.Def_RP_EtLin_RelD`: S4-EtLin, RelD: **`h1cEquiv` is `Λ`-linear**
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--   * `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
--   * `S4.Def_RP_EtArith_C1b_S3G`: S4-EtArith-C1b, (O1) sub-target S3 for a generic chart
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_2b.hex_69.Def_RPLib_FX_Degen_001

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 001

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_RelIso3`: S4-EtCompact, O9c assembly A7h (RelIso3): `H¹_c(U, G) ≃ H1c`
* `S4.Def_RP_EtLin_RelD`: S4-EtLin, RelD: **`h1cEquiv` is `Λ`-linear**
* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
* `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
* `S4.Def_RP_EtArith_C1b_S3G`: S4-EtArith-C1b, (O1) sub-target S3 for a generic chart
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_RelIso3 =====
section

/-!
# S4-EtCompact, O9c assembly A7h (RelIso3): `H¹_c(U, G) ≃ H1c`

* `phi_surjective`, `phi_bijective`, **`h1LshEquiv`**, **`h1cEquiv`**.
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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

variable [IsNoetherianRing A]

/-- **(O9c) `H¹_c(U, G) ≃ H1c(ρ_G, ⊤, I)`** with `H¹_c` via the compactification `U ⊆ P¹`. -/
def h1cEquiv (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) :
    (CurveHn.P1.cptOf j).Hc Λ Set.univ G 1 ≃+
    CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  (CurveHn.P1.hcLshEquiv j G 1).trans (h1LshEquiv j K hG S hS hη)

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLin_RelD =====
section

/-!
# S4-EtLin, RelD: **`h1cEquiv` is `Λ`-linear**

**`h1cEquivL`**: `H¹_c(U, G) ≃ₗ[Λ] H1c(ρ_G, ⊤, I)` (`H¹_c` via the compactification `U ⊆ P¹`), the composite of
`CurveHn.P1.hcLshEquivL` and `h1LshEquivL`; its underlying map is S4-EtCompact's `h1cEquiv` (`h1cEquivL_apply`, `rfl`).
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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

variable [IsNoetherianRing A]

theorem h1cEquivL_apply (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j) (hη : P1.genPt k ∈ Set.range j)
    (x : (CurveHn.P1.cptOf j).Hc Λ Set.univ G 1) : h1cEquivL j K hG S hS hη x = h1cEquiv j K hG S hS hη x :=
  rfl

end RamanujanPetersson.EtCompact.RelDat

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

theorem map_id_apply' {C : Type*} [Category C] (P : Cᵒᵖ ⥤ ModuleCat.{u} Λ) (V : C) (y : P.obj (op V)) :
    (P.map (𝟙 (op V))).hom y = y := by
  rw [CategoryTheory.Functor.map_id]
  rfl

end Sq

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_C1_PsiK =====
section

/-!
# S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'

* `trI_sig`: `trI` of `P1.cptOfSig` is `e^*(pushId) ≫ pushId⁻¹` (`bcCell_id`);
* `trW_cBiso`: `trW ≫ cBiso = e^*(cBiso) ≫ trJ_G ≫ j_!(φ)`;
* `aP := pullIsoRes ≪≫ res(cAiso) ≪≫ aIso : j^* X₁ ≅ G`, `aP_hom`, `aP_inv` (through `cBiso` and the unit);
* `keyP` (KEY'): `σ^*(aP⁻¹) ≫ sqQ ≫ j^*(trW) ≫ aP = φ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelDat
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLeray

section Gen

/-- Generic: an inverse of a natural map is natural. -/
theorem nat_inv_gen {C : Type*} [Category C] {X Y X' Y' : C} (u : X ⟶ X') (v : Y ⟶ Y') (ui : X' ⟶ X)
    (vi : Y' ⟶ Y) (f : X ⟶ Y) (g : X' ⟶ Y') (hn : u ≫ g = f ≫ v) (hu : ui ≫ u = 𝟙 X') (hv : v ≫ vi = 𝟙 Y) :
    g ≫ vi = ui ≫ f := by
  rw [← Category.id_comp g, ← hu]
  simp only [Category.assoc]
  rw [reassoc_of% hn, hv, Category.comp_id]

end Gen

section Key

end Key

end RamanujanPetersson.EtArithC1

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

/-- `spHom'` with the chart replaced by any open immersion `c : Spec A0 ⟶ P` and a closed point `y`, `c y = s`. -/
def c1gSpC (s : P) (hcs : c y = s) (G : EtSh Λ (Spec (CommRingCat.of A))) :
    stalk Λ ((push j Λ).obj G) s ⟶ stalk Λ G (GenBr.genPt A) :=
  eqToHom (congrArg (stalk Λ ((push j Λ).obj G)) hcs.symm) ≫
    (GalTr.resTrIso c y Λ ((push j Λ).obj G)).inv ≫
    ((geomPtAt y).stalkF Λ).map ((pushResBC c j Λ).hom.app G) ≫
    spMap k A0 y hy ((push (pullback.fst c j) Λ).obj ((res (pullback.snd c j) Λ).obj G)) ≫
    (GenTr.genIso A0 A (pullback.fst c j) (pullback.snd c j) Λ G).hom

/-- `c1gSpC` at `s = c y`, applied. -/
theorem c1gSpC_apply (G : EtSh Λ (Spec (CommRingCat.of A))) (v : stalk Λ ((push j Λ).obj G) (c y)) :
    (c1gSpC k Λ A0 c j y hy (c y) rfl G).hom v =
      (GenTr.genIso A0 A (pullback.fst c j) (pullback.snd c j) Λ G).hom.hom
        ((spMap k A0 y hy ((push (pullback.fst c j) Λ).obj ((res (pullback.snd c j) Λ).obj G))).hom
          ((((geomPtAt y).stalkF Λ).map ((pushResBC c j Λ).hom.app G)).hom
            ((GalTr.resTrIso c y Λ ((push j Λ).obj G)).inv.hom v))) :=
  rfl

end S3G

section Bridge

variable (k : Type) [Field k] [IsAlgClosed k] (Λ : Type) [CommRing Λ]

/-- `SpPr.spHom'` is `c1gSpC` at the chart `p1Chart k s` and the point `p1Pt k s`. -/
theorem c1g_spHom'_unfS {A : Type} [CommRing A] [IsDomain A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
    [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) (G : EtSh Λ (Spec (CommRingCat.of A))) :
    SpPr.spHom' j s hs G =
      haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
      c1gSpC k Λ (Polynomial k) (p1Chart k s) j (p1Pt k s) (isClosed_p1Pt k s hs) s (p1Chart_p1Pt k s) G :=
  rfl

end Bridge

end RamanujanPetersson.Degeneration

end


end


