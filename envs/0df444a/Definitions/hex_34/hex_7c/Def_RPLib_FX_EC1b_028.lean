-- Prove2me | Definitions.hex_34.hex_7c.Def_RPLib_FX_EC1b_028
-- name    : RPLib_FX_EC1b_028
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:25:25.559303+00:00
-- url     : https://prove2.me/theorems/347c2051-34d1-585b-9a18-e77047b3cbcf
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 028
-- statement:
--   File 028 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
--   * `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
--   * `S4.Def_RP_EtArith_C1_ChainH`: S4-EtArith-C1, R2b' (ChainH): `h1LshEquiv` on extension classes over `c = P1.cptOf j`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_ca.hex_82.Def_RPLib_FX_EC1b_003
import Definitions.hex_f9.hex_8c.Def_RPLib_FX_EC1b_013
import Definitions.hex_7d.hex_79.Def_RPLib_FX_EC1b_014
import Definitions.hex_bf.hex_cb.Def_RPLib_FX_EC1b_016
import Definitions.hex_5e.hex_4e.Def_RPLib_FX_EC1b_022

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 028

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
* `S4.Def_RP_EtArith_C1_RelEMap`: S4-EtArith-C1, R1b (RelEMap): the relative class is invariant under morphisms of extensions
* `S4.Def_RP_EtArith_C1_ChainH`: S4-EtArith-C1, R2b' (ChainH): `h1LshEquiv` on extension classes over `c = P1.cptOf j`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_AsmS =====
section

/-!
# S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`

* `asm_gen`: the pure-algebra assembly step (`E₁ x₁ = [T p₀]`, `E₁ x₀ = [p₀]`, `E₂ [T p] = F (E₂ [p])`);
* `BdSigE`: the boundary hypothesis of `relE_sig` as a predicate;
* `hSA1`, `hηA1`, `bInf`: the boundary `{∞}` of `A¹ ⊆ P¹`;
* `f1A1`, `g1A1`, `zero1A1`, **`hS1A1`**: the `σ`-transported sequence `S₁` of `S₀` on `A¹` (typed as in `relE_sig`),
  `arithHc_clsA1`: `arithHc [S₀] = [S₁]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 Polynomial

section Gen

end Gen

section GenB

end GenB

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX)

omit [IsAlgClosed k] [Finite Λ] in
theorem arithHc_clsA1 {X₂ : EtSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P}
    (f : ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂)
    (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P) (zero : f ≫ g = 0)
    (hS0 : (ShortComplex.mk f g zero).ShortExact) :
    arithHc (P1.cptOfSig τ (chartA1 k) (specAut τA) hU) W 1 (clsH hS0) =
      clsH (hS1A1 k τ τA Λ hU W f g zero hS0) :=
  arithHc_cls (P1.cptOfSig τ (chartA1 k) (specAut τA) hU) W f g zero hS0

end A1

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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- **The relative class is invariant under morphisms of extensions** (lifts `ε_b` pushed along `θ₂`). -/
theorem RExt.relEOf_map (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1)
    (hε : ∀ b : Bd j, (((geomPtAt b.1).stalkF Λ).map E.g).hom (ε b) = oneStalk Λ b.1) :
    E'.relEOf K hG (fun b => (((geomPtAt b.1).stalkF Λ).map φ.θ₂).hom (ε b)) (fun b => φ.eps b.1 (ε b) (hε b)) =
      E.relEOf K hG ε hε := by
  have hm : (res j Λ).map φ.θ₂ ≫ (res j Λ).map E'.g ≫ (resUnitIsoOf (Λ := Λ) j).hom =
      (res j Λ).map E.g ≫ (resUnitIsoOf (Λ := Λ) j).hom := by
    rw [← Functor.map_comp_assoc, φ.w₂]
  have h2 := congrArg (fun q => ModuleCat.Hom.hom (((geomPtAt (genPt A)).stalkF Λ).map q) E.lift) hm
  rw [Functor.map_comp _ ((res j Λ).map φ.θ₂), ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  have hw : gs A ((res j Λ).map E'.g ≫ (resUnitIsoOf (Λ := Λ) j).hom) (gs A ((res j Λ).map φ.θ₂) E.lift) =
      oneStalk Λ (genPt A) := h2.trans E.lift_spec
  rw [E'.relEOf_eq K hG _ _ _ hw]
  exact relClass_map' (fun b : Bd j => Inert.inertP1 K j b.1) (E.hR K hG) (E'.hR K hG)
    (gs A ((res j Λ).map φ.θ₂)) φ.gs_i (fun g v => fibRep_natural A K (E.hP hG) (E'.hP hG) _ g v)
    E.lift (E.wbOf ε) _ (fun b => (φ.gs_wbOf ε b).symm) (E.wb_p ε hε E.lift E.lift_spec) (E.wbOf_fix K hG ε)
    (E.hcl K hG E.lift) (E'.wb_p _ (fun b => φ.eps b.1 (ε b) (hε b)) _ hw) (E'.wbOf_fix K hG _) (E'.hcl K hG _)

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_ChainH =====
section

/-!
# S4-EtArith-C1, R2b' (ChainH): `h1LshEquiv` on extension classes over `c = P1.cptOf j`

* `RHom.relE_eq`: `relE` is invariant under a morphism of extensions into one whose sub-object has zero
  boundary stalks;
* `h1Lsh_cls`: `h1LshEquiv [S ∘ cBiso] = relE (mkE (S ∘ cBiso ∘ lshIso))` (generic `cls3_gen`, `PhiHom_eq_relE`);
(`h1cEquiv_cls` in ChainE.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPBC.EtMV

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

/-- `relE` is invariant under `φ : E ⟶ E'` when `E'.X₁` has zero boundary stalks. -/
theorem RHom.relE_eq {E E' : RExt j G} (φ : RHom E E') (hX : ∀ b : Bd j, IsZero (stalk Λ E'.X₁ b.1)) :
    E'.relE K hG = E.relE K hG := by
  rw [← E'.relEOf_eq_relE K hG hX (fun b => (((geomPtAt b.1).stalkF Λ).map φ.θ₂).hom (E.eps b.1))
    (fun b => φ.eps b.1 (E.eps b.1) (E.eps_spec b.1))]
  exact RExt.relEOf_map (φ := φ) (K := K) (hG := hG) (fun b => E.eps b.1) (fun b => E.eps_spec b.1)

end RamanujanPetersson.EtArithC1

end

end


