-- Prove2me | Definitions.hex_e4.hex_47.Def_RPLib_FX_EtArithC2_010
-- name    : RPLib_FX_EtArithC2_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T21:21:01.856259+00:00
-- url     : https://prove2.me/theorems/e447f709-c3c3-5c83-b979-fd4d6581c4d4
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 010
-- statement:
--   File 010 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
--   * `S4.Def_RP_EtArith_C2_SpIP`: S4-EtArith-C2 I2b: the injection `H_x̄ ↪ (G_η̄)^{I(x)}` with the inertia group of `π₁(U)`
--   * `S4.Def_RP_EtArith_C2_PushSt`: S4-EtArith-C2 I1a: `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` through the specialization map
--   * `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
--   * `S4.Def_RP_EtArith_C2_SpNat`: S4-EtArith-C2 I2d: naturality of the inertia injection (levelwise compatibility)
--   * `S4.Def_RP_EtArith_C2_PushH`: S4-EtArith-C2 I1c: `H_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly for `H` on `A¹` with `H ≅ j_* (H|_U)` at `x`
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_7a.hex_7b.Def_RPLib_FX_EtArithC2_002
import Definitions.hex_d6.hex_fa.Def_RPLib_FX_EtArithC2_004
import Definitions.hex_91.hex_1f.Def_RPLib_FX_EtArithC2_007
import Definitions.hex_75.hex_1e.Def_RPLib_FX_EtArithC2_008

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 010

Declarations of the formalization of the trace formula for a lisse Weil sheaf G of Λ-modules on
U = A^1 minus the zeros of a polynomial over the algebraic closure of a finite field, in fundamental-group
(cone complex) form: the sum over U(F_{q^m}) of the traces of Frobenius on the stalks of G equals the
alternating trace of Frobenius on the compactly supported cochain complex of the monodromy representation
(trace_formula_U), and of the Frobenius-equivariant identification of the stalk of j_* G at a puncture with
the inertia invariants of the generic stalk (kEquivH_arithPt), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Weil sheaf and
closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_*,
RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB2_*, RPLib_FX_EtArithB3_* and RPLib_FX_EtArithC1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
* `S4.Def_RP_EtArith_C2_SpIP`: S4-EtArith-C2 I2b: the injection `H_x̄ ↪ (G_η̄)^{I(x)}` with the inertia group of `π₁(U)`
* `S4.Def_RP_EtArith_C2_PushSt`: S4-EtArith-C2 I1a: `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` through the specialization map
* `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
* `S4.Def_RP_EtArith_C2_SpNat`: S4-EtArith-C2 I2d: naturality of the inertia injection (levelwise compatibility)
* `S4.Def_RP_EtArith_C2_PushH`: S4-EtArith-C2 I1c: `H_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly for `H` on `A¹` with `H ≅ j_* (H|_U)` at `x`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B1_KLink =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`

For a `k`-point `x₀ : Spec k ⟶ Spec A` and `x₁ = movePt x₀` (so `x₁ ≫ σ = Spec τk ≫ x₀`), with separable residue
embeddings, the identifications `kPtStalkIso` carry EtArith-P's `stkT` to SpTwB's `stkTg` for the semilinear
`thK : Ω_{t₀} → Ω_{t₁}` read off from `Spec τk` (`kLink`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  (τk : k ≃+* k) (τA : A ≃+* A) (x₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
  (h₀ : PtSep x₀) (h₁ : PtSep (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))

/-- `thK` is `τA`-semilinear over the residue maps. -/
theorem thK_chi (r : A) : thK k A τk τA x₀ h₀ h₁ ((chi (ptCtr x₀)).hom r) =
    (chi (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).hom (τA r) := by
  have h : Spec.map (chi (ptCtr x₀) ≫ CommRingCat.ofHom (thK k A τk τA x₀ h₀ h₁)) =
      Spec.map (CommRingCat.ofHom (τA : A →+* A) ≫
        chi (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))) :=
    (Spec.map_comp _ _).trans ((congrArg (· ≫ _) (specMap_thK k A τk τA x₀ h₀ h₁)).trans
      ((congrArg (_ ≫ ·) (Spec.map_preimage (geomPtAt (ptCtr x₀)).pt)).trans
        ((fK_w k A τk τA x₀ h₀ h₁).trans ((congrArg (· ≫ _)
          (Spec.map_preimage (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).pt)).symm.trans
          (Spec.map_comp _ _).symm))))
  exact congrArg (fun f => f.hom r) (Spec.map_inj.mp h)

/-- **The fibre identity behind `kLink`.** -/
theorem kLink_fib (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt (ptCtr x₀)).point.fiber.obj W) :
    (kPtIso (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.hom.app ((etPull (EtArithA.specAut τA).hom).obj W)
      ((fiberMapIso (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).hom.app W
        ((EtPBC.C1.ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
          (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm).hom.app W
            ((kPtIso x₀ h₀).hom.hom.app W a))) =
    (fiberMapIso (EtArithA.specAut τA).hom (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)))).hom.app W
      ((EtPBC.C1.ptMor (geomPtAt (ptCtr x₀)) ((geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).map (EtArithA.specAut τA).hom)
        (Spec.map (CommRingCat.ofHom (thK k A τk τA x₀ h₀ h₁)))
        (thS_w A τA _ _ (thK k A τk τA x₀ h₀ h₁) (thK_chi k A τk τA x₀ h₀ h₁))).hom.app W a) := by
  apply fiber_ext
  apply pullback.hom_ext
  · have lhs := (Category.assoc _ _ _).trans (congrArg ((EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.left ≫ ·)
      ((EtArithP.liftOf_fMI_hom_fst (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) W _).trans
        ((EtArithP.liftOf_ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
          (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm W _).trans
          (congrArg ((mvSq τk (EtArithA.specAut τA) x₀).σ ≫ ·) (kPtIso_hom_left k A x₀ h₀ W a)))))
    have rhs := (EtArithP.liftOf_fMI_hom_fst (EtArithA.specAut τA).hom (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))) W _).trans
      ((EtArithP.liftOf_ptMor (geomPtAt (ptCtr x₀)) ((geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).map (EtArithA.specAut τA).hom)
        (Spec.map (CommRingCat.ofHom (thK k A τk τA x₀ h₀ h₁)))
        (thS_w A τA _ _ (thK k A τk τA x₀ h₀ h₁) (thK_chi k A τk τA x₀ h₀ h₁)) W a).trans
        (congrArg (· ≫ ((geomPtAt (ptCtr x₀)).liftOf a).left) (specMap_thK k A τk τA x₀ h₀ h₁)))
    have hfK : fK k A τk τA x₀ h₀ h₁ ≫ ((geomPtAt (ptCtr x₀)).liftOf a).left =
        (EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.left ≫ Spec.map (CommRingCat.ofHom (τk : k →+* k)) ≫ (EK k A x₀ h₀).hom.left ≫
          ((geomPtAt (ptCtr x₀)).liftOf a).left :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
    exact lhs.trans (hfK.symm.trans rhs.symm)
  · exact (Over.w _).trans (Over.w _).symm

variable (Λ : Type) [CommRing Λ]

/-- **EtArith-P's `stkT` is `stkTg` under `kPtStalkIso`.** -/
theorem kLink (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)
    (y : stalk Λ G (ptCtr x₀)) :
    ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x₀).hom
      (((kPtStalkIso Λ x₀ h₀).hom.app G).hom y)) =
    (stkTg A τA (ptCtr x₀) (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) (thK k A τk τA x₀ h₀ h₁) (thK_chi k A τk τA x₀ h₀ h₁) Λ G φG).hom y := by
  obtain ⟨j, z, rfl⟩ := EtPBC.C1.exists_germ (geomPtAt (ptCtr x₀)) G.obj y
  have g1 := EtSpecial.sheafFiber_germ (kPtIso x₀ h₀).hom G j.1 j.2 z
  have g2 := EtPBC.C1.stalkMor_germ (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
    (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm Λ G j.1
    ((kPtIso x₀ h₀).hom.hom.app j.1 j.2) z
  have g3 := EtArithP.pullStalkIso_inv_germ (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) G j.1
    ((EtPBC.C1.ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
      (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm).hom.app j.1
        ((kPtIso x₀ h₀).hom.hom.app j.1 j.2)) z
  have g4 := EtArithP.stalkF_map_germ (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) φG.hom ((etPull (EtArithA.specAut τA).hom).obj j.1)
    ((fiberMapIso (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).hom.app j.1
      ((EtPBC.C1.ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
        (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm).hom.app j.1
          ((kPtIso x₀ h₀).hom.hom.app j.1 j.2)))
    (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z)
  have g5 := EtSpecial.sheafFiber_germ (kPtIso (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv G ((etPull (EtArithA.specAut τA).hom).obj j.1)
    ((fiberMapIso (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).hom.app j.1
      ((EtPBC.C1.ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
        (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm).hom.app j.1
          ((kPtIso x₀ h₀).hom.hom.app j.1 j.2)))
    ((φG.hom.hom.app (op ((etPull (EtArithA.specAut τA).hom).obj j.1))).hom (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z))
  refine (congrArg (fun v => ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom
    ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x₀).hom v)) g1).trans ?_
  refine (congrArg (fun v => ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom
    ((((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).stalkF Λ).map φG.hom).hom
      (((pullStalkIso (EtArithA.specAut τA).hom Λ (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).inv.app G).hom v))) g2).trans ?_
  refine (congrArg (fun v => ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom
    ((((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).stalkF Λ).map φG.hom).hom v)) g3).trans ?_
  refine (congrArg (fun v => ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom v) g4).trans ?_
  refine g5.trans (Eq.trans ?_ (stkTg_germ A τA _ _ _ (thK_chi k A τk τA x₀ h₀ h₁) Λ G φG j.1 j.2 z).symm)
  exact congrArg (fun p => ((geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj j.1)
    p G.obj).hom ((φG.hom.hom.app (op ((etPull (EtArithA.specAut τA).hom).obj j.1))).hom
      (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z))) (kLink_fib k A τk τA x₀ h₀ h₁ j.1 j.2)

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C2_SpIP =====
section

/-!
# S4-EtArith-C2 I2b: the injection `H_x̄ ↪ (G_η̄)^{I(x)}` with the inertia group of `π₁(U)`

* `dirIso j' i Λ H G e η : H_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and
  `e : i^* G ≅ j'^* H` (`resTrIso`, `e`, `resTrIso`), Galois equivariant (`dirIso_galRep`);
  `genDir`: the generic stalks `H_η̄ ≅ G_η̄` over spectra of domains, equivariant for `genGal` (`genDir_galRep`);
* on `P¹`: for `j : U = Spec A ⟶ P¹` an open immersion, `s` a closed point with chart `p1Chart k s : A¹ ⟶ P¹` and
  point `x = p1Pt k s`, a sheaf `H` on the chart `A¹` and `G` lisse on `U` with `e : G|_V ≅ H|_V` on the overlap
  `V = A¹ ×_{P¹} U`:
  **`spP1 : H_x̄ →ₗ (G_η̄)^{I_s}`** (`I_s = inertP1 K j s ≤ π₁(U)`, EtCompact's inertia group at `s`, `G_η̄` the fibre
  representation `EssSurj.fibRep`), the specialization map followed by `genDir`, and
  **`spP1_injective`** (I2): it is injective when `H^0_c(A¹, H) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert

section Dir

end Dir

section GenD

end GenD

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

/-- **`sp` followed by `genP1` lands in `(G_η̄)^{I_s}`.** -/
theorem spP1_mem (y : stalk Λ H (p1Pt k s)) :
    (genP1 j s H G e).hom.hom ((spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom y) ∈
      invH (EssSurj.fibRep A K G hG) (inertP1 K j s) := by
  rw [← map_II_eq_inertP1 K j s hs, ← invH_genToPi1 K G hG]
  intro σ' hσ'
  obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 hσ'
  have h1 := genP1_galRep j s H G e σ ((spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom y)
  rw [(spMap_mem_invH k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H y) σ hσ] at h1
  exact h1.symm

/-- **I2 at a puncture**: `H_x̄ →ₗ (G_η̄)^{I_s}`, `x = p1Pt k s`. -/
def spP1 : stalk Λ H (p1Pt k s) →ₗ[Λ] invH (EssSurj.fibRep A K G hG) (inertP1 K j s) :=
  LinearMap.codRestrict _
    ((genP1 j s H G e).hom.hom ∘ₗ (spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom)
    (spP1_mem K j s hs H G hG e)

theorem spP1_val (y : stalk Λ H (p1Pt k s)) :
    (spP1 K j s hs H G hG e y : stalk Λ G (GenBr.genPt A)) =
      (genP1 j s H G e).hom.hom ((spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom y) := rfl

end P1

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_PushSt =====
section

/-!
# S4-EtArith-C2 I1a: `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` through the specialization map

For `j : U = Spec A ⟶ P¹` an open immersion, `s` a closed point, the chart `p1Chart k s : A¹ ⟶ P¹` with
`x = p1Pt k s` over `s`, `V = A¹ ×_{P¹} U` with `fst : V ⟶ A¹`, `snd : V ⟶ U`, and `G` lisse on `U`:
* `pushC j s G = fst_* snd^* G`: `j_* G` on the chart `A¹` (`res (p1Chart k s) (j_* G) ≅ pushC` by `pushResBC`);
* `eC`: the gluing `G|_V ≅ (pushC)|_V` (counit of `res ⊣ push` for `fst`), so that `spP1` of C2 SpIP applies;
* `betaC : (j_* G)_s̄ ≅ (pushC)_x̄` (`resTrIso`, `pushResBC`), and **`spP1_betaC`**: `spP1 ∘ betaC` is EtCompact's
  `stalkEquivInert'`;
* **`pushStEquiv : (pushC)_x̄ ≃ₗ (G_η̄)^{I_s}`** with **`pushStEquiv_apply`**: its underlying map is `spP1`
  (specialization `x ⇝ η` followed by `genP1`), and `spP1_pushC_bijective`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtCompact.SpPr

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)

/-- `betaC` followed by `sp` and `genIso` is EtCompact's `spHom'`. -/
theorem betaC_spHom' : haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
    (betaC j s G).hom ≫ spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) (pushC j s G) ≫
      (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).hom =
      spHom' j s hs G := by
  rw [betaC, spHom']
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rfl

/-- **`spP1 ∘ betaC = stalkEquivInert'`** (values in `G_η̄`). -/
theorem spP1_betaC_val (z : stalk Λ ((push j Λ).obj G) s) :
    (spP1 K j s hs (pushC j s G) G hG (eC j s G) ((betaC j s G).hom.hom z) : stalk Λ G (GenBr.genPt A)) =
      (stalkEquivInert' j s hs K G hG z : stalk Λ G (GenBr.genPt A)) := by
  rw [spP1_val, stalkEquivInert'_val, genP1_pushC, ← betaC_spHom', ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]

theorem spP1_betaC (z : stalk Λ ((push j Λ).obj G) s) :
    spP1 K j s hs (pushC j s G) G hG (eC j s G) ((betaC j s G).hom.hom z) = stalkEquivInert' j s hs K G hG z :=
  Subtype.ext (spP1_betaC_val K j s hs G hG z)

/-- **The underlying map of `pushStEquiv` is the specialization map `spP1`.** -/
theorem pushStEquiv_apply (y : stalk Λ (pushC j s G) (p1Pt k s)) :
    pushStEquiv K j s hs G hG y = spP1 K j s hs (pushC j s G) G hG (eC j s G) y := by
  have e : (betaC j s G).hom.hom ((betaC j s G).inv.hom y) = y :=
    congrArg (fun f => ModuleCat.Hom.hom f y) (betaC j s G).inv_hom_id
  rw [pushStEquiv, LinearEquiv.trans_apply, isoLE_symm_apply, ← spP1_betaC, e]

theorem spP1_pushC_bijective : Function.Bijective (spP1 K j s hs (pushC j s G) G hG (eC j s G)) := by
  have h : ⇑(spP1 K j s hs (pushC j s G) G hG (eC j s G)) = ⇑(pushStEquiv K j s hs G hG) :=
    funext fun y => (pushStEquiv_apply K j s hs G hG y).symm
  rw [h]
  exact (pushStEquiv K j s hs G hG).bijective

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_PushFr =====
section

/-!
# S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly

Setting of C2 SpIP: `j : U = Spec A ⟶ P¹` open, `s` closed with chart `A¹ = Spec k[X]` and `p1Pt k s`, `H` on the
chart, `G` lisse on `U`, `e : G|_V ≅ H|_V`; now `H` carries a Weil structure `φH` for `σ = specAut τA` on `A¹`, and
`x : Spec k ⟶ A¹` is a `k`-point over `F_(q^r)` centred at `p1Pt k s`.
* `kSt : H_{kPt x} ≅ H_{p1Pt k s}` (`kPtStalkIso`), `spP1_kSt`: `spP1 ∘ kSt = genP1 ∘ sp_x` (B1 `spK`);
* `frobGen = genP1 ∘ Φ_H ∘ genP1⁻¹` on `G_η̄` and `genP1_phiG`: `genP1 ∘ (Φ_H ρ_H(g)) = frobGen ρ_G(θ g) ∘ genP1`
  (`θ = thetaP1 j s`, so the geometric part acts through `Gal(η_U)` and `π₁(U)`);
* **`spP1_arithPt`**: `spP1 (Frob_x y) = w (spP1 y)`, `w = ∏_{i<r} frobGen ∘ ρ_G(θ g_i)`, with EtArith-B1's
  Frobenius conditions `StepCond` for the `g_i` at `x` (any `H`, I2 + Frobenius);
* **I1 for `j_* G`** (`H = pushC j s G`, `e = eC`, any Weil structure `φ` on it): `pushKEquiv :
  (j_* G)_{kPt x} ≃ₗ (G_η̄)^{I_s}` (bijective: C2 PushSt) and **`pushSt_arithPt`**: it carries `Frob_x` to `w`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtArithP

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

/-- **`spP1 ∘ kSt = genP1 ∘ sp_x`.** -/
theorem spP1_kSt (x : Spec (CommRingCat.of k) ⟶ A1 k) (hx : PtSep x) (hxs : ptCtr x = p1Pt k s)
    (hc : IsClosed ({ptCtr x} : Set (A1 k))) (y : ((EtArithA.kPt x).stalkF Λ).obj H) :
    (spP1 K j s hs H G hG e ((kSt s H x hx hxs).hom.hom y) : stalk Λ G (GenBr.genPt A)) =
      (genP1 j s H G e).hom.hom ((EtArithB1.spK k (Polynomial k) Λ H x hx hc).hom y) := by
  have hk : (kSt s H x hx hxs).hom ≫ spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H =
      EtArithB1.spK k (Polynomial k) Λ H x hx hc := by
    rw [kSt, Iso.trans_hom, Category.assoc, eqToIso.hom, spMap_eqToHom k (Polynomial k) H hxs hc, EtArithB1.spK,
      Iso.app_hom, Iso.symm_hom]
  rw [spP1_val, ← hk, ModuleCat.hom_comp, LinearMap.comp_apply]

/-! ### I1 for `j_* G` -/

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_SpNat =====
section

/-!
# S4-EtArith-C2 I2d: naturality of the inertia injection (levelwise compatibility)

* **`dirIso_natural`, `genDir_natural`, `genP1_natural`**: the generic comparisons commute with sheaf maps
  `φ_H : H ⟶ H'`, `φ_G : G ⟶ G'` compatible with the gluing isomorphisms `e`, `e'`;
* **`spP1_natural`**: `spP1` (I2 at a puncture) commutes with such maps;
* **`spMap_resSc`**: the specialization map commutes with EtArith-B2's change of coefficients `resSc φ`
  (`φ : Λ' →+* Λ`, e.g. `Λ_(n+1) ⟶ Λ_n`) through `resScStalk`; with `spMap_natural` this makes the levelwise
  injections of a compatible system `H_(n+1) ⟶ resSc H_n` compatible.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtSpecial RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert

section Dir

end Dir

section GenD

end GenD

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  {H H' : EtSh Λ (A1 k)} {G G' : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (hG' : IsLisse Λ G')
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)
  (e' : (res (pullback.snd (p1Chart k s) j) Λ).obj G' ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H')
  (φH : H ⟶ H') (φG : G ⟶ G')
  (he : e.hom ≫ (res (pullback.fst (p1Chart k s) j) Λ).map φH = (res (pullback.snd (p1Chart k s) j) Λ).map φG ≫ e'.hom)

include he in
/-- **`spP1` is natural** in compatible sheaf maps. -/
theorem spP1_natural (y : stalk Λ H (p1Pt k s)) :
    (spP1 K j s hs H' G' hG' e' ((((geomPtAt (p1Pt k s)).stalkF Λ).map φH).hom y) : stalk Λ G' (GenBr.genPt A)) =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map φG).hom (spP1 K j s hs H G hG e y) := by
  have a := congrArg (fun f => ModuleCat.Hom.hom f y)
    (spMap_natural k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) φH)
  have b := congrArg (fun f => ModuleCat.Hom.hom f
    ((spMap k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs) H).hom y)) (genP1_natural j s e e' φH φG he)
  exact (congrArg (genP1 j s H' G' e').hom.hom a).trans b

end P1

section Sc

end Sc

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_PushH =====
section

/-!
# S4-EtArith-C2 I1c: `H_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly for `H` on `A¹` with `H ≅ j_* (H|_U)` at `x`

Setting of C2 SpIP (`H` on the chart `A¹` at `s`, `G` lisse on `U`, `e : G|_V ≅ H|_V`):
* `uC : H ⟶ pushC j s G` (= `j_* G` on the chart), the adjunct of `e⁻¹` (the unit `H ⟶ j_* j^* H` up to `e`), with
  `he_uC` (it matches `e` and `eC`) and **`spP1_uC`**: `spP1` of `j_* G` after `uC_x̄` is `spP1` of `H`;
* **`spP1_bijective_of_uC`**: if `uC` is bijective on the stalk at `x = p1Pt k s` (`H` is the middle extension at
  `x`), then `spP1 : H_x̄ ⟶ (G_η̄)^{I_s}` is bijective; `spP1EquivOf` the resulting `≃ₗ`;
* with a Weil structure `φH` on `H` and a `k`-point `x` over `F_(q^r)` centred at `p1Pt k s`: `kEquivH :
  H_{kPt x} ≃ₗ (G_η̄)^{I_s}` and **`kEquivH_arithPt`**: it carries `Frob_x` to the Frobenius word of C2 PushFr.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtArithP

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

/-- **`spP1 (j_* G) ∘ uC_x̄ = spP1 H`.** -/
theorem spP1_uC (y : stalk Λ H (p1Pt k s)) :
    spP1 K j s hs (pushC j s G) G hG (eC j s G) ((((geomPtAt (p1Pt k s)).stalkF Λ).map (uC j s H G e)).hom y) =
      spP1 K j s hs H G hG e y := by
  apply Subtype.ext
  rw [spP1_natural K j s hs hG hG e (eC j s G) (uC j s H G e) (𝟙 G) (he_uC j s H G e) y, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, LinearMap.id_apply]

/-- **`H_x̄ ≅ (G_η̄)^{I_s}`** once `uC` is bijective on the stalk at `x` (`H` is `j_*` of `G` at `x`). -/
theorem spP1_bijective_of_uC
    (hu : Function.Bijective (((geomPtAt (p1Pt k s)).stalkF Λ).map (uC j s H G e)).hom) :
    Function.Bijective (spP1 K j s hs H G hG e) := by
  have h : ⇑(spP1 K j s hs H G hG e) =
      ⇑(spP1 K j s hs (pushC j s G) G hG (eC j s G)) ∘ (((geomPtAt (p1Pt k s)).stalkF Λ).map (uC j s H G e)).hom :=
    funext fun y => (spP1_uC K j s hs H G hG e y).symm
  rw [h]
  exact (spP1_pushC_bijective K j s hs G hG).comp hu

/-- The linear equivalence `H_x̄ ≃ₗ (G_η̄)^{I_s}` with underlying map `spP1`. -/
def spP1EquivOf (hu : Function.Bijective (((geomPtAt (p1Pt k s)).stalkF Λ).map (uC j s H G e)).hom) :
    stalk Λ H (p1Pt k s) ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (inertP1 K j s) :=
  LinearEquiv.ofBijective (spP1 K j s hs H G hG e) (spP1_bijective_of_uC K j s hs H G hG e hu)

theorem spP1EquivOf_apply (hu : Function.Bijective (((geomPtAt (p1Pt k s)).stalkF Λ).map (uC j s H G e)).hom)
    (y : stalk Λ H (p1Pt k s)) : spP1EquivOf K j s hs H G hG e hu y = spP1 K j s hs H G hG e y := rfl

variable (hu : Function.Bijective (((geomPtAt (p1Pt k s)).stalkF Λ).map (uC j s H G e)).hom)

/-- **`H_{kPt x} ≃ₗ (G_η̄)^{I_s}`** for a `k`-point `x` centred at `p1Pt k s`. -/
def kEquivH (x : Spec (CommRingCat.of k) ⟶ A1 k) (hx : PtSep x) (hxs : ptCtr x = p1Pt k s) :
    ((EtArithA.kPt x).stalkF Λ).obj H ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (inertP1 K j s) :=
  (kSt s H x hx hxs).toLinearEquiv.trans (spP1EquivOf K j s hs H G hG e hu)

theorem kEquivH_val (x : Spec (CommRingCat.of k) ⟶ A1 k) (hx : PtSep x) (hxs : ptCtr x = p1Pt k s)
    (y : ((EtArithA.kPt x).stalkF Λ).obj H) :
    (kEquivH K j s hs H G hG e hu x hx hxs y : stalk Λ G (GenBr.genPt A)) =
      (spP1 K j s hs H G hG e ((kSt s H x hx hxs).hom.hom y) : stalk Λ G (GenBr.genPt A)) := by
  rw [kEquivH, LinearEquiv.trans_apply, spP1EquivOf_apply, isoLE_apply]

end RamanujanPetersson.EtArithC2

end


end


