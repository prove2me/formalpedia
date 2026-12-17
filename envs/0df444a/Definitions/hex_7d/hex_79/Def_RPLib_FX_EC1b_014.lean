-- Prove2me | Definitions.hex_7d.hex_79.Def_RPLib_FX_EC1b_014
-- name    : RPLib_FX_EC1b_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:02:14.675488+00:00
-- url     : https://prove2.me/theorems/7d79e467-4dc8-5864-81f0-5e213c55e5e7
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 014
-- statement:
--   File 014 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_SigE`: S4-EtArith-C1, R3b (SigE): the generic-stalk comparison `Θ` for `e^*` over `σ = specAut τA`
--   * `S4.Def_RP_EtArith_C1_SigR`: S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)
--   * `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
--   * `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
--   * `S4.Def_RP_EtArith_C1_PsiW`: S4-EtArith-C1, R3c-3 (PsiW): `ψ` is the Weil Frobenius `Φ_η` on the generic stalk
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_95.hex_67.Def_RPLib_FX_EC1b_001
import Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
import Definitions.hex_92.hex_e6.Def_RPLib_FX_EC1b_004
import Definitions.hex_8f.hex_d3.Def_RPLib_FX_EC1b_006
import Definitions.hex_6c.hex_8f.Def_RPLib_FX_EC1b_008
import Definitions.hex_1e.hex_f6.Def_RPLib_FX_EC1b_010

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 014

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_SigE`: S4-EtArith-C1, R3b (SigE): the generic-stalk comparison `Θ` for `e^*` over `σ = specAut τA`
* `S4.Def_RP_EtArith_C1_SigR`: S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)
* `S4.Def_RP_EtArith_C1_PsiK`: S4-EtArith-C1, R3c-2 (PsiK): `trW` against `cBiso`, the open-side iso `aP`, and KEY'
* `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
* `S4.Def_RP_EtArith_C1_PsiW`: S4-EtArith-C1, R3c-3 (PsiW): `ψ` is the Weil Frobenius `Φ_η` on the generic stalk
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_SigE =====
section

/-!
# S4-EtArith-C1, R3b (SigE): the generic-stalk comparison `Θ` for `e^*` over `σ = specAut τA`

`j : Spec A ⟶ Y` an open immersion, `e : Y ≅ Y` with `j ≫ e = σ ≫ j` (`σ = specAut τA`):
* `resPullSig : e^* ⋙ res_j ≅ res_j ⋙ σ^*` (`pullIsoRes`, `pullCompIso'`);
* `Th X : (res_j e^* X)_η̄ ≅ (res_j X)_η̄` (`resPullSig`, then B1's `eG`);
* `Th_natural` (in `X`) and **`Th_fibRep`**: `Θ (fibRep h v) = fibRep (adPi⁻¹ h) (Θ v)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithB1

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  {Y : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (e : Y ≅ Y)
  (hU : j ≫ e.hom = (EtArithA.specAut τA).hom ≫ j)

/-- `Θ` is natural in `X`. -/
theorem Th_natural {X X' : EtSh Λ Y} (a : X ⟶ X') :
    ((geomPtAt (genPt A)).stalkF Λ).map ((res j Λ).map ((pull e.hom Λ).map a)) ≫
        (Th A K τA s τK hs hτ Λ j e hU X').hom =
      (Th A K τA s τK hs hτ Λ j e hU X).hom ≫ ((geomPtAt (genPt A)).stalkF Λ).map ((res j Λ).map a) := by
  have hn := (resPullSig A τA Λ j e hU).hom.naturality a
  simp only [Functor.comp_map] at hn
  simp only [Th, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Category.assoc, ← Functor.map_comp, hn, Functor.map_comp, Category.assoc,
    eG_natural A K τA s τK hs hτ Λ ((res j Λ).map a), Category.assoc]

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_SigR =====
section

/-!
# S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)

`c = P1.cptOf j`, `d = P1.cptOfSig τ j σ hU` (`σ = specAut τA`), `W` a Weil sheaf on `(U, σ)`, `X₁ = c.ext (cut univ W.G)`.
For `S₀ : 0 → X₁ → X₂ → Λ → 0` and `S₁ : 0 → X₁ → eP^* X₂ → Λ → 0` with first map `trW⁻¹ ≫ eP^* f`:
* `psiM`/`psiW`: `ψ = a ∘ (res trW) ∘ Θ_{X₁}⁻¹ ∘ a⁻¹` on `G_η̄`;
* `sigR_hi` (`Θ_{X₂}⁻¹ ∘ i₀ = i₁ ∘ ψ`), `sigR_hρ` (`Θ_{X₂}⁻¹ (ρ₀ (adPi⁻¹ g) v) = ρ₁ g (Θ_{X₂}⁻¹ v)`);
* **`relE_sig`**: under `BdSig` (`w'₁ b = Θ_{X₂}⁻¹ (ρ₀ (h_b) w'₀ (τ_b))`), `relE (cE S₁)` is the class of
  `twP adPi⁻¹ ψ ρ τ_B h_B (relPair of cE S₀)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k)
  (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (hU : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j) (W : WeilSh Λ (P1.cptOfSig τ j (specAut τA) hU).eX)

/-- `ψ` on `G_η̄` as a morphism: `a⁻¹`, `Θ_{X₁}⁻¹`, `res trW`, `a`. -/
def psiM : stalk Λ W.G (genPt A) ⟶ stalk Λ W.G (genPt A) :=
  ((geomPtAt (genPt A)).stalkF Λ).map ((res j Λ).mapIso (cAiso j) ≪≫ aIso j W.G).inv ≫
    (Th A K τA s τK hs hτ Λ j (sigP1 τ) hU (((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G))).inv ≫
    ((geomPtAt (genPt A)).stalkF Λ).map ((res j Λ).map (trW (P1.cptOfSig τ j (specAut τA) hU) W).hom) ≫
    ((geomPtAt (genPt A)).stalkF Λ).map ((res j Λ).mapIso (cAiso j) ≪≫ aIso j W.G).hom

/-- `ψ := a ∘ (res trW) ∘ Θ_{X₁}⁻¹ ∘ a⁻¹` on `G_η̄`. -/
abbrev psiW : stalk Λ W.G (genPt A) →ₗ[Λ] stalk Λ W.G (genPt A) := (psiM τ A K τA s τK hs hτ Λ j hU W).hom

variable {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P}
  (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P)
  (zero : f ≫ g = 0) (hS0 : (ShortComplex.mk f g zero).ShortExact)
  {f1 : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ (pull (sigP1 τ).hom Λ).obj X₂}
  {g1 : (pull (sigP1 τ).hom Λ).obj X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P} {zero1 : f1 ≫ g1 = 0}
  (hS1 : (ShortComplex.mk f1 g1 zero1).ShortExact)

/-- **`Θ_{X₂}⁻¹ ∘ i₀ = i₁ ∘ ψ`.** -/
theorem sigR_hi (hf1 : f1 = (trW (P1.cptOfSig τ j (specAut τA) hU) W).inv ≫ (pull (sigP1 τ).hom Λ).map f)
    (m : stalk Λ W.G (genPt A)) :
    (Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom (gs A (cE j f g zero hS0).SU.f m) =
      gs A (cE j f1 g1 zero1 hS1).SU.f (psiW τ A K τA s τK hs hτ Λ j hU W m) := by
  have hn := Th_natural A K τA s τK hs hτ Λ j (sigP1 τ) hU f
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
  have hF1 : ((geomPtAt (genPt A)).stalkF Λ).map ((res j Λ).map f1) =
      ((geomPtAt (genPt A)).stalkF Λ).map ((res j Λ).map (trW (P1.cptOfSig τ j (specAut τA) hU) W).inv) ≫
        ((geomPtAt (genPt A)).stalkF Λ).map ((res j Λ).map ((pull (sigP1 τ).hom Λ).map f)) := by
    subst hf1
    exact (congrArg ((geomPtAt (genPt A)).stalkF Λ).map (Functor.map_comp _ _ _)).trans (Functor.map_comp _ _ _)
  have h := gen_hi _ _ (Iso.map_hom_inv_id _ _) _ _ _ _
    (((geomPtAt (genPt A)).stalkF Λ).mapIso ((res j Λ).mapIso (trW (P1.cptOfSig τ j (specAut τA) hU) W))).hom_inv_id
    _ _ hn _ (Functor.map_comp ((geomPtAt (genPt A)).stalkF Λ) _ _) _ _
    (Functor.map_comp ((geomPtAt (genPt A)).stalkF Λ) ((res j Λ).mapIso (cAiso j) ≪≫ aIso j W.G).inv
      ((res j Λ).map f1)) hF1
  exact congrArg (fun φ => φ.hom m) h

end RamanujanPetersson.EtArithC1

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

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k) {A : Type} [CommRing A] [IsDomain A]
  (τA : A ≃+* A) {Λ : Type} [CommRing Λ] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (hU : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j)

/-- **`trW ≫ cBiso = e^*(cBiso) ≫ trJ_G ≫ j_!(φ)`.** -/
theorem trW_cBiso (W : WeilSh Λ (P1.cptOfSig τ j (specAut τA) hU).eX) :
    (trW (P1.cptOfSig τ j (specAut τA) hU) W).hom ≫ (cBiso j (G := W.G)).hom =
      (pull (sigP1 τ).hom Λ).map (cBiso j (G := W.G)).hom ≫
        (trJ Λ (P1.cptOfSig τ j (specAut τA) hU)).hom.app W.G ≫ (lsh j Λ).map W.φ.hom := by
  simp only [trW, cutTrIso_eq, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, extTr_hom_app,
    Category.assoc]
  rw [trI_sig, cBiso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  refine trWc_gen (push (CurveHn.P1.cptOf j).i Λ) (pull (sigP1 τ).hom Λ) (lsh (CurveHn.P1.cptOf j).j Λ)
    (pushId Λ (P1 k)) _ _ _ _ _ _
    ((lsh j Λ).map ((pull (P1.cptOfSig τ j (specAut τA) hU).eX.hom Λ).map (cutUnivIso W.G).hom)) ?_ ?_
  · exact (trJ Λ (P1.cptOfSig τ j (specAut τA) hU)).hom.naturality (cutUnivIso W.G).hom
  · simp only [lsh_cptOf_map, ← CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]

theorem aP_hom (G : EtSh Λ (Spec (CommRingCat.of A))) :
    (aP j G).hom = (pull j Λ).map (cBiso j (G := G)).hom ≫ etaI j G := by
  simp only [aP, cAiso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, aIso_hom, Functor.map_comp,
    Category.assoc]
  rw [resLshIso_cnt, ← (pullIsoRes j Λ).hom.naturality_assoc]
  rfl

theorem aP_inv (G : EtSh Λ (Spec (CommRingCat.of A))) :
    (aP j G).inv = (lshPullAdj j Λ).unit.app G ≫ (pull j Λ).map (cBiso j (G := G)).inv := by
  refine Iso.inv_ext ?_
  rw [aP_hom, Category.assoc, reassoc_of% (etaI_unit j G), Iso.map_hom_inv_id]

/-- `j^*j_!(φ) ≫ η_G⁻¹ = η_{G'}⁻¹ ≫ φ`. -/
theorem etaI_natural {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G' ⟶ G) :
    (pull j Λ).map ((lsh j Λ).map φ) ≫ etaI j G = etaI j G' ≫ φ :=
  nat_inv_gen ((lshPullAdj j Λ).unit.app G') ((lshPullAdj j Λ).unit.app G) (etaI j G') (etaI j G) φ _
    ((lshPullAdj j Λ).unit_naturality φ) (etaI_unit j G') (unit_etaI j G)

section Key

variable (W : WeilSh Λ (P1.cptOfSig τ j (specAut τA) hU).eX)

theorem keyP_h3 : (pull (specAut τA).hom Λ).map ((pull j Λ).map (cBiso j (G := W.G)).inv) ≫
    (Mate.sqQ j j (sigP1 τ).hom (specAut τA).hom hU.symm).hom.app
      (((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G)) =
    (Mate.sqQ j j (sigP1 τ).hom (specAut τA).hom hU.symm).hom.app ((lsh j Λ).obj W.G) ≫
      (pull j Λ).map ((pull (sigP1 τ).hom Λ).map (cBiso j (G := W.G)).inv) :=
  (Mate.sqQ j j (sigP1 τ).hom (specAut τA).hom hU.symm).hom.naturality (cBiso j (G := W.G)).inv

theorem keyP_h4 : (pull j Λ).map (trW (P1.cptOfSig τ j (specAut τA) hU) W).hom ≫
    (pull j Λ).map (cBiso j (G := W.G)).hom =
    (pull j Λ).map ((pull (sigP1 τ).hom Λ).map (cBiso j (G := W.G)).hom) ≫
      (pull j Λ).map ((trJ Λ (P1.cptOfSig τ j (specAut τA) hU)).hom.app W.G) ≫
        (pull j Λ).map ((lsh j Λ).map W.φ.hom) := by
  rw [← CategoryTheory.Functor.map_comp, trW_cBiso, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]

theorem keyP_h5 : (pull j Λ).map ((pull (sigP1 τ).hom Λ).map (cBiso j (G := W.G)).inv) ≫
    (pull j Λ).map ((pull (sigP1 τ).hom Λ).map (cBiso j (G := W.G)).hom) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, Iso.map_inv_hom_id]
  exact (pull j Λ).map_id _

theorem keyP_h2 : (pull (specAut τA).hom Λ).map (aP j W.G).inv =
    (pull (specAut τA).hom Λ).map ((lshPullAdj j Λ).unit.app W.G) ≫
      (pull (specAut τA).hom Λ).map ((pull j Λ).map (cBiso j (G := W.G)).inv) := by
  rw [aP_inv, CategoryTheory.Functor.map_comp]

/-- **KEY'**: `σ^*(aP⁻¹) ≫ sqQ ≫ j^*(trW) ≫ aP = φ`. -/
theorem keyP :
    (pull (specAut τA).hom Λ).map (aP j W.G).inv ≫
      (Mate.sqQ j j (sigP1 τ).hom (specAut τA).hom hU.symm).hom.app
        (((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G)) ≫
        (pull j Λ).map (trW (P1.cptOfSig τ j (specAut τA) hU) W).hom ≫ (aP j W.G).hom = W.φ.hom :=
  keyP_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (aP_hom j W.G) (keyP_h2 τ τA j hU W) (keyP_h3 τ τA j hU W)
    (keyP_h4 τ τA j hU W) (keyP_h5 τ τA j hU W) (keyP_h6 τ τA j hU W) (etaI_natural j W.φ.hom) (unit_etaI j _)

end Key

end RamanujanPetersson.EtArithC1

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

end Alg

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  {j : Spec (CommRingCat.of A) ⟶ P1 k} [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable {E E' : RExt j G} (φ : RHom E E')

/-- `gs (θ) (w'_b)` for any `θ : X₂ ⟶ X'`, written out. -/
theorem RExt.gs_wbOf_map {X' : EtSh Λ (P1 k)} (θ : E.X₂ ⟶ X') (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1) (b : Bd j) :
    gs A ((res j Λ).map θ) (E.wbOf ε b) =
      vS Λ j • (spHom' j b.1 (bd_closed j b) ((res j Λ).obj X')).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app X')).hom
          ((((geomPtAt b.1).stalkF Λ).map θ).hom (ε b))) := by
  have hun : (resAdj j Λ).unit.app E.X₂ ≫ (push j Λ).map ((res j Λ).map θ) =
      θ ≫ (resAdj j Λ).unit.app X' := by
    have h := (resAdj j Λ).unit.naturality θ
    rw [Functor.id_map, Functor.comp_map] at h
    exact h.symm
  have hmor : ((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app E.X₂) ≫
      spHom' j b.1 (bd_closed j b) ((res j Λ).obj E.X₂) ≫
        ((geomPtAt (genPt A)).stalkF Λ).map ((res j Λ).map θ) =
      ((geomPtAt b.1).stalkF Λ).map θ ≫ ((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app X') ≫
        spHom' j b.1 (bd_closed j b) ((res j Λ).obj X') := by
    rw [← spHom'_natural, ← Functor.map_comp_assoc, hun, Functor.map_comp, Category.assoc]
  have hel := congrArg (fun q => ModuleCat.Hom.hom q (ε b)) hmor
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at hel
  rw [RExt.wbOf, LinearMap.map_smul, ← hel]

theorem RHom.gs_wbOf (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1) (b : Bd j) :
    gs A ((res j Λ).map φ.θ₂) (E.wbOf ε b) =
      E'.wbOf (fun b => (((geomPtAt b.1).stalkF Λ).map φ.θ₂).hom (ε b)) b := by
  rw [E.gs_wbOf_map φ.θ₂ ε b, RExt.wbOf]

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_PsiW =====
section

/-!
# S4-EtArith-C1, R3c-3 (PsiW): `ψ` is the Weil Frobenius `Φ_η` on the generic stalk

* `keyR` (KEY, `res` form): `σ^*(a⁻¹) ≫ resPullSig⁻¹ ≫ res(trW) ≫ a = φ` (from `keyP`, `resPullSig_inv_app`);
* `psiM_eq`: `psiM = (phiIso W.G W.φ).hom` (`eG_natural`), `psiW_eq` (linear maps).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPBC RamanujanPetersson.EtArithB1

section Gen

end Gen

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k)
  (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (hU : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j) (W : WeilSh Λ (P1.cptOfSig τ j (specAut τA) hU).eX)

/-- **KEY** (`res` form). -/
theorem keyR : (pull (specAut τA).hom Λ).map ((res j Λ).mapIso (cAiso j) ≪≫ aIso j W.G).inv ≫
    (resPullSig A τA Λ j (sigP1 τ) hU).inv.app (((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G)) ≫
      (res j Λ).map (trW (P1.cptOfSig τ j (specAut τA) hU) W).hom ≫
        ((res j Λ).mapIso (cAiso j) ≪≫ aIso j W.G).hom = W.φ.hom := by
  rw [resPullSig_inv_app]
  exact keyR_gen _ _ _ _ _ _ _ _ _ _
    (by rw [← CategoryTheory.Functor.map_comp]; rfl)
    ((pullIsoRes j Λ).hom.naturality (trW (P1.cptOfSig τ j (specAut τA) hU) W).hom) (keyP τ τA j hU W)

/-- **`ψ = Φ_η`**: the twisting automorphism of the generic stalk is the Weil Frobenius of `W`. -/
theorem psiM_eq : psiM τ A K τA s τK hs hτ Λ j hU W = (phiIso A K τA s τK hs hτ Λ W.G W.φ).hom :=
  psi_gen ((geomPtAt (genPt A)).stalkF Λ) ((res j Λ).mapIso (cAiso j) ≪≫ aIso j W.G).inv
    ((res j Λ).mapIso (cAiso j) ≪≫ aIso j W.G).hom
    ((pull (specAut τA).hom Λ).map ((res j Λ).mapIso (cAiso j) ≪≫ aIso j W.G).inv)
    ((resPullSig A τA Λ j (sigP1 τ) hU).inv.app (((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G)))
    ((res j Λ).map (trW (P1.cptOfSig τ j (specAut τA) hU) W).hom) W.φ.hom
    (eG A K τA s τK hs hτ Λ W.G).inv
    (eG A K τA s τK hs hτ Λ ((res j Λ).obj (((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G)))).inv
    (nat_inv_gen (eG A K τA s τK hs hτ Λ W.G).hom
      (eG A K τA s τK hs hτ Λ ((res j Λ).obj (((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G)))).hom
      _ _ _ _ (eG_natural A K τA s τK hs hτ Λ ((res j Λ).mapIso (cAiso j) ≪≫ aIso j W.G).inv).symm
      (Iso.inv_hom_id _) (Iso.hom_inv_id _))
    (keyR τ A τA Λ j hU W)

/-- **`ψ = Φ_η`** as linear maps. -/
theorem psiW_eq : psiW τ A K τA s τK hs hτ Λ j hU W = (phiIso A K τA s τK hs hτ Λ W.G W.φ).hom.hom :=
  congrArg ModuleCat.Hom.hom (psiM_eq τ A K τA s τK hs hτ Λ j hU W)

end RamanujanPetersson.EtArithC1

end

end


