-- Prove2me | Definitions.hex_f9.hex_8c.Def_RPLib_FX_EC1b_013
-- name    : RPLib_FX_EC1b_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:57:49.828069+00:00
-- url     : https://prove2.me/theorems/f98cfa10-3ea8-51dc-8774-c8d29c5450ed
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 013
-- statement:
--   File 013 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_RelE`: S4-EtArith-C1, R1a (RelE): the relative class of ANY extension `0 → X₁ → X₂ → Λ_{P¹} → 0`
--   * `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
--   * `S4.Def_RP_EtArith_C1b_SpPullS`: S4-Degeneration, C1G 12/15: **twisted specialization of `σ^*G` for an arbitrary lift `S`** (v3)
--   * `S4.Def_RP_EtArith_C1b_Unit`: S4-EtArith-C1b: the unit of `res_j ⊣ push_j` against `e^*` (base change cell)
--   * `S4.Def_RP_Degeneration_K8E`: S4-Degeneration, K8a G6b: the stalk of `G_ψ` at a point of degree `i + 1` in the pi1 model, with Frobenius
--   * `S4.Def_RP_EtArith_C1b_Inv`: S4-Degeneration, C1G 3/15: **`BdSigE` only sees `hB` modulo inertia** (generic `U ⊆ P¹`)
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_40.hex_43.Def_RPLib_FX_EtCupB_004
import Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
import Definitions.hex_92.hex_e6.Def_RPLib_FX_EC1b_004
import Definitions.hex_6c.hex_8f.Def_RPLib_FX_EC1b_008
import Definitions.hex_4f.hex_35.Def_RPLib_FX_EC1b_009
import Definitions.hex_1e.hex_f6.Def_RPLib_FX_EC1b_010

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 013

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_RelE`: S4-EtArith-C1, R1a (RelE): the relative class of ANY extension `0 → X₁ → X₂ → Λ_{P¹} → 0`
* `S4.Def_RP_EtArith_C1_AsmS`: S4-EtArith-C1a, R6 (AsmS): assembly helpers on `A¹`
* `S4.Def_RP_EtArith_C1b_SpPullS`: S4-Degeneration, C1G 12/15: **twisted specialization of `σ^*G` for an arbitrary lift `S`** (v3)
* `S4.Def_RP_EtArith_C1b_Unit`: S4-EtArith-C1b: the unit of `res_j ⊣ push_j` against `e^*` (base change cell)
* `S4.Def_RP_Degeneration_K8E`: S4-Degeneration, K8a G6b: the stalk of `G_ψ` at a point of degree `i + 1` in the pi1 model, with Frobenius
* `S4.Def_RP_EtArith_C1b_Inv`: S4-Degeneration, C1G 3/15: **`BdSigE` only sees `hB` modulo inertia** (generic `U ⊆ P¹`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_RelE =====
section

/-!
# S4-EtArith-C1, R1a (RelE): the relative class of ANY extension `0 → X₁ → X₂ → Λ_{P¹} → 0`

S4-EtCompact's `relD j s K hG` is the relative class of the pulled-back injective presentation `pbSES s`.
Here the same construction is done for an arbitrary short exact sequence on `P¹` ending in `Λ_{P¹}` whose
first term restricts to `G` on `U` (bundled as `RExt j G`), with the boundary lifts `ε_b` as a parameter:
* `RExt`, `RExt.SU`, `RExt.hSU`, `RExt.lift`, `RExt.eps`, `RExt.wbOf`, **`RExt.relEOf`**, **`RExt.relE`**;
* `RExt.relEOf_eq` (any lift `w` at `η̄` computes it), `RExt.eps_unique` (the lift `ε_b` is unique when
  the stalk of `X₁` at `b` vanishes), `RExt.relEOf_eq_relE`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (G : EtSh Λ (Spec (CommRingCat.of A)))

variable {j G} (E : RExt j G)

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

theorem RExt.wbOf_fix (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1) (b : Bd j) :
    ∀ τ ∈ Inert.inertP1 K j b.1, EssSurj.fibRep A K _ (E.hP hG) τ (E.wbOf ε b) = E.wbOf ε b := by
  have hval := stalkEquivInert'_val j b.1 (bd_closed j b) K ((res j Λ).obj E.X₂) (E.hP hG)
    ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app E.X₂)).hom (ε b))
  have hm : E.wbOf ε b ∈ invH (EssSurj.fibRep A K _ (E.hP hG)) (Inert.inertP1 K j b.1) := by
    rw [RExt.wbOf, ← hval]
    exact (invH _ _).smul_mem _ (stalkEquivInert' j b.1 (bd_closed j b) K _ (E.hP hG) _).2
  exact hm

/-- **The relative class of the extension** with boundary lifts `ε`. -/
def RExt.relEOf (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1)
    (hε : ∀ b : Bd j, (((geomPtAt b.1).stalkF Λ).map E.g).hom (ε b) = oneStalk Λ b.1) :
    CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  RelAlg.relClass (fun b : Bd j => Inert.inertP1 K j b.1) (E.hR K hG) E.lift (E.wbOf ε)
    (E.wb_p ε hε E.lift E.lift_spec) (E.wbOf_fix K hG ε) (E.hcl K hG E.lift)

/-- **The relative class of the extension** (chosen boundary lifts). -/
def RExt.relE : CurveCoh.H1c (EssSurj.fibRep A K G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1) :=
  E.relEOf K hG (fun b => E.eps b.1) (fun b => E.eps_spec b.1)

/-- **Any lift of `1` at `η̄` computes the class.** -/
theorem RExt.relEOf_eq (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1)
    (hε : ∀ b : Bd j, (((geomPtAt b.1).stalkF Λ).map E.g).hom (ε b) = oneStalk Λ b.1)
    (w : stalk Λ ((res j Λ).obj E.X₂) (genPt A))
    (hw : gs A ((res j Λ).map E.g ≫ (resUnitIsoOf (Λ := Λ) j).hom) w = oneStalk Λ (genPt A)) :
    E.relEOf K hG ε hε = RelAlg.relClass (fun b : Bd j => Inert.inertP1 K j b.1) (E.hR K hG) w (E.wbOf ε)
      (E.wb_p ε hε w hw) (E.wbOf_fix K hG ε) (E.hcl K hG w) :=
  RelAlg.relClass_congr _ (E.hR K hG) E.lift w (E.wbOf ε)
    (by rw [LinearMap.comp_apply, LinearMap.comp_apply]
        exact congrArg (unitCoord Λ (genPt A)) (E.lift_spec.trans hw.symm)) _ _ (E.wbOf_fix K hG ε) _ _

/-- **`relEOf` is `relE`** when the stalks of `X₁` at the boundary vanish. -/
theorem RExt.relEOf_eq_relE (hX : ∀ b : Bd j, IsZero (stalk Λ E.X₁ b.1)) (ε : ∀ b : Bd j, stalk Λ E.X₂ b.1)
    (hε : ∀ b : Bd j, (((geomPtAt b.1).stalkF Λ).map E.g).hom (ε b) = oneStalk Λ b.1) :
    E.relEOf K hG ε hε = E.relE K hG := by
  have h := funext (fun b : Bd j => E.eps_unique b.1 (hX b) (ε b) (E.eps b.1) (hε b) (E.eps_spec b.1))
  subst h
  rfl

end RamanujanPetersson.EtArithC1

end

end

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

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k)
  (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (hU : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j) (W : WeilSh Λ (P1.cptOfSig τ j (specAut τA) hU).eX)
  {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P}
  (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P)
  (zero : f ≫ g = 0) (hS0 : (ShortComplex.mk f g zero).ShortExact)
  {f1 : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ (pull (sigP1 τ).hom Λ).obj X₂}
  {g1 : (pull (sigP1 τ).hom Λ).obj X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P} {zero1 : f1 ≫ g1 = 0}
  (hS1 : (ShortComplex.mk f1 g1 zero1).ShortExact)

/-- The boundary hypothesis `BdSig` of `relE_sig` (`w'₁ b = Θ_{X₂}⁻¹ (ρ₀ (h_b) w'₀ (τ_B b))`) as a predicate. -/
def BdSigE [IsIntegrallyClosed A] [IsNoetherianRing A] (hG : IsLisse Λ W.G) (τB : Bd j → Bd j)
    (hB : Bd j → Pi1 A K) : Prop :=
  ∀ b, (cE j f1 g1 zero1 hS1).wbOf (fun b => (cE j f1 g1 zero1 hS1).eps b.1) b =
      (Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom (EssSurj.fibRep A K _ ((cE j f g zero hS0).hP hG) (hB b)
        ((cE j f g zero hS0).wbOf (fun b => (cE j f g zero hS0).eps b.1) (τB b)))

end GenB

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX)

omit [IsAlgClosed k] [Finite Λ] in
theorem zero1A1 {X₂ : EtSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P}
    (f : ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂)
    (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P) (zero : f ≫ g = 0) :
    f1A1 k τ τA Λ hU W f ≫ g1A1 k τ τA Λ hU g = 0 :=
  comp_zero_gen (pull (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eP.hom Λ) _ f g _ zero

omit [IsAlgClosed k] [Finite Λ] in
/-- `S₁ = (σ^* S₀)` with its ends identified (`trW`, `pullUnit`) is short exact. -/
theorem hS1A1 {X₂ : EtSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P}
    (f : ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂)
    (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P) (zero : f ≫ g = 0)
    (hS0 : (ShortComplex.mk f g zero).ShortExact) :
    (ShortComplex.mk (f1A1 k τ τA Λ hU W f) (g1A1 k τ τA Λ hU g) (zero1A1 k τ τA Λ hU W f g zero)).ShortExact :=
  ParNec.shortExact_endMod (hS0.map_of_exact (pull (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eP.hom Λ))
    (trW (P1.cptOfSig τ (chartA1 k) (specAut τA) hU) W)
    (EtPBC.EtMV.pullUnit Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eP.hom).symm

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1b_SpPullS =====
section

/-!
# S4-Degeneration, C1G 12/15: **twisted specialization of `σ^*G` for an arbitrary lift `S`** (v3)

`c1g_sp_pull_tw` (part 2 of v2) with `eG⁻¹` (built from the chosen `sLift`) replaced by
`c1gEinv S G = pullStalkIso⁻¹ ∘ stalkMor (Spec S) : G_η̄ ⟶ (σ^*G)_η̄` for any `S` with `S ∘ ι = ι ∘ τA`:

**`c1g_sp_pull_twS`**: one `g ∈ Gal(η)` such that for every sheaf `G` on `Spec A` and `x ∈ G_{t̄₁}`
  `sp_{t₂}^{σ^*G} (tr_θ x) = c1gEinv S G (g · sp_{t₁}^G x)`.
For `S = sLift A K s τK hs`, `c1gEinv S G = (eG A K τA s τK hs hτ Λ G).inv` (`c1g_einv_sLift`, by `eG_inv_apply`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithB1

section Einv

variable (A : Type) [CommRing A] [IsDomain A] (τA : A ≃+* A)
  (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A))
  (hS : ∀ a : A, S (iotaG A a) = iotaG A (τA a)) (Λ : Type) [CommRing Λ]

-- real mathematics assumed here: none

/-- For `S = sLift`, `c1gEinv` is `eG⁻¹`. -/
theorem c1g_einv_sLift (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
    (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
    (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (G : EtSh Λ (Spec (CommRingCat.of A))) :
    c1gEinv A τA (sLift A K s τK hs) (sLift_iotaG A K τA s τK hs hτ) Λ G =
      (eG A K τA s τK hs hτ Λ G).inv := by
  -- from Def_RP_EtArith_B1_SpTwB.lean (`eG_inv_apply`, `rfl`); `c1gSigSp (sLift ..) = sigSp ..` by `rfl`
  ext v
  -- CHECK: `c1gSigSp A (sLift A K s τK hs)` and `sigSp A K s τK hs` (Def_RP_EtArith_B1_FibSig.lean) are both
  --   `Spec.map (CommRingCat.ofHom (sLift ..))` (definitional); fallback: `rw [c1gEinv, ModuleCat.hom_comp,
  --   LinearMap.comp_apply]; exact (eG_inv_apply A K τA s τK hs hτ Λ G v).symm`
  exact (eG_inv_apply A K τA s τK hs hτ Λ G v).symm
-- real mathematics assumed here: none

end Einv

section Tw

-- the variables of `Def_RP_EtArith_B1_SpTwB.lean`, with `S, hS` in place of `K, s, τK, hs, hτ`

-- real mathematics assumed here: none (`c1g_fib_twS`, proved in C1G_FibS)

end Tw

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Unit =====
section

/-!
# S4-EtArith-C1b: the unit of `res_j ⊣ push_j` against `e^*` (base change cell)

`j : Spec A ⟶ Y` open immersion, `e : Y ≅ Y`, `hU : j ≫ e = σ ≫ j` (`σ = specAut τA`). Then
  `e^*(unit_X) ≫ bcCell(res_j X) ≫ j_*(resPullSig⁻¹ X) = unit_{e^*X}`   (`c1g_unit_bc`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCupB

section Unit

variable (A : Type) [CommRing A] (τA : A ≃+* A) (Λ : Type) [CommRing Λ]
  {Y : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (e : Y ≅ Y)
  (hU : j ≫ e.hom = (EtArithA.specAut τA).hom ≫ j)

/-- **The unit identity** for the base change cell of `hU`. -/
theorem c1g_unit_bc (X : EtSh Λ Y) :
    (pull e.hom Λ).map ((resAdj j Λ).unit.app X) ≫
        (bcCell Λ (EtArithA.specAut τA).hom e.hom j j hU).app ((res j Λ).obj X) ≫
          (push j Λ).map ((EtArithC1.resPullSig A τA Λ j e hU).inv.app X) =
      (resAdj j Λ).unit.app ((pull e.hom Λ).obj X) := by
  rw [c1g_resUnit j X, c1g_resUnit j ((pull e.hom Λ).obj X), ← Category.assoc, bcCell_transpose,
    Category.assoc, ← Functor.map_comp]
  congr 2
  rw [EtArithA.sqQ_hom_app_pc', c1g_resPullSig_inv_app]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]
-- real mathematics assumed here: none

end Unit

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_Degeneration_K8E =====
section

/-!
# S4-Degeneration, K8a G6b: the stalk of `G_ψ` at a point of degree `i + 1` in the pi1 model, with Frobenius

Over `F_{q'} ⊆ K` (`q' = p^n`) with `τ^(i+1) = Frob_{q'}` (`hτi`), S4-EtArith-C1's data at degree `i + 1` are
`τ' = tauPow τ i`, `τA = mapEquiv τ'`, `τK = tauK FK K[X] τA`, `hs = hsR`, `hU = chartA1_sigP1 τ'`:
* **`tauPow_frobK`**: `τ = Frob_{p^e}` gives `tauPow τ i = Frob_{p^(e(i+1))}`;
* `hsR`, `fibW'`: C1's `hs` at `Frob_{p^n}` and the fibre Weil sheaf `fibW' = L_ψ(f_s) ⊗ F^(i+1)`;
* `BdAllA1`: `BdSigE` for every extension (the C1b input);
* `eA1W`: C1's `eA1` with the named `H` instances `hMod`/`hAddG` (S4-Lisse2D), so that later `trans` junctions
  compare small instance terms.
`eK8`, `eK8_apply`, `k8_frobA1`, `eK8_frob` are in `Def_RP_Degeneration_K8E2` (PERF split, s24).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2 RamanujanPetersson.EtArithB2T
  RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP RamanujanPetersson.EtLeray
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg
  RamanujanPetersson.EtCompact.RelDat Polynomial

section Gen

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G)

/-- **The C1b input**: `BdSigE` for every extension `0 → j_!G → X₂ → Λ → 0` on `P¹ ⊇ A¹`. -/
def BdAllA1 (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK) : Prop :=
  ∀ {X₂ : EtSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P}
    (f : ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂)
    (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P) (zero : f ≫ g = 0)
    (hS0 : (ShortComplex.mk f g zero).ShortExact),
    BdSigE τ k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) hU W f g zero hS0
      (hS1A1 k τ τA Λ hU W f g zero hS0) hG τB hB

end Gen

section Deg

end Deg

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtArith_C1b_Inv =====
section

/-!
# S4-Degeneration, C1G 3/15: **`BdSigE` only sees `hB` modulo inertia** (generic `U ⊆ P¹`)

**`c1g_bdSigE_congr`**: if `BdSigE τB hB` holds and `(hB b)⁻¹ hB' b ∈ I_{τB b}` for every `b`, then
`BdSigE τB hB'` holds: the right side of `BdSigE b` is `Θ⁻¹ (ρ(hB b) w₀(τB b))` and `w₀(τB b)` is
`I_{τB b}`-fixed (`RExt.wbOf_fix`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 Polynomial

section GenB

-- the `GenB` variables of `Def_RP_EtArith_C1_AsmS.lean`
variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k)
  (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (hU : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j) (W : WeilSh Λ (P1.cptOfSig τ j (specAut τA) hU).eX)
  {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P}
  (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P)
  (zero : f ≫ g = 0) (hS0 : (ShortComplex.mk f g zero).ShortExact)
  {f1 : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ (pull (sigP1 τ).hom Λ).obj X₂}
  {g1 : (pull (sigP1 τ).hom Λ).obj X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P} {zero1 : f1 ≫ g1 = 0}
  (hS1 : (ShortComplex.mk f1 g1 zero1).ShortExact)

/-- **`BdSigE` is invariant under changing `hB` by inertia at `τB b`.** -/
theorem c1g_bdSigE_congr [IsIntegrallyClosed A] [IsNoetherianRing A] (hG : IsLisse Λ W.G)
    (τB : Bd j → Bd j) (hB hB' : Bd j → Pi1 A K)
    (hS : BdSigE τ A K τA s τK hs hτ Λ j hU W f g zero hS0 hS1 hG τB hB)
    (hI : ∀ b : Bd j, (hB b)⁻¹ * hB' b ∈ Inert.inertP1 K j (τB b).1) :
    BdSigE τ A K τA s τK hs hτ Λ j hU W f g zero hS0 hS1 hG τB hB' := by
  -- from Def_RP_EtArith_C1_AsmS.lean (`BdSigE`), Def_RP_EtArith_C1_RelE.lean (`RExt.wbOf_fix`, `RExt.hP`),
  -- Def_RP_EtSheaves_EssSurj.lean (`fibRep` is a `Representation`)
  intro b
  refine (hS b).trans ?_
  rw [show hB' b = hB b * ((hB b)⁻¹ * hB' b) from (mul_inv_cancel_left (hB b) (hB' b)).symm,
    map_mul (EssSurj.fibRep A K _ ((cE j f g zero hS0).hP hG)), Module.End.mul_apply,
    (cE j f g zero hS0).wbOf_fix K hG (fun b => (cE j f g zero hS0).eps b.1) (τB b) _ (hI b)]
-- real mathematics assumed here: none

end GenB

end RamanujanPetersson.Degeneration

end


end


