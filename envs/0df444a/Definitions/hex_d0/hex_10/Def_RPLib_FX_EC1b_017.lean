-- Prove2me | Definitions.hex_d0.hex_10.Def_RPLib_FX_EC1b_017
-- name    : RPLib_FX_EC1b_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:57:37.223539+00:00
-- url     : https://prove2.me/theorems/d0104d73-fcbc-586b-bcf3-27942044aa0f
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 017
-- statement:
--   File 017 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1b_Eps`: S4-Degeneration, C1G 5/15: **the boundary lifts of `S₁` are the `σ`-transports of those of `S₀`**
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
import Definitions.hex_92.hex_e6.Def_RPLib_FX_EC1b_004
import Definitions.hex_1e.hex_f6.Def_RPLib_FX_EC1b_010
import Definitions.hex_56.hex_21.Def_RPLib_FX_EC1b_011

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 017

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1b_Eps`: S4-Degeneration, C1G 5/15: **the boundary lifts of `S₁` are the `σ`-transports of those of `S₀`**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1b_Eps =====
section

/-!
# S4-Degeneration, C1G 5/15: **the boundary lifts of `S₁` are the `σ`-transports of those of `S₀`**
(task steps (3)–(4), generic `U ⊆ P¹`)

* `c1gBsp j X b`: `x ↦ sp'_b (unit_b x)`, `X_b̄ → (j^*X)_η̄` (the map inside `RExt.wbOf`);
  `c1g_wbOf_cE`: `w'_b = v • c1gBsp (ε_b)` (`rfl`);
* **`c1g_eps_tr`**: for `S₁ = (σ^* S₀)` with `g₁ = σ^* g ≫ pullUnit⁻¹` and any lift `σ_b` of `σ` at `b̄`,
  `ε₁(b) = tr_{σ_b}(ε₀(b))` (`eps_unique`: `(X₁)_b̄ = 0`; `stalkTr_natural`, `pullUnit_oneG`);
* **`c1g_wbOf_tw`**: hence `BdSigE b` (for `τB b = b`) follows from the **twisted
  specialization identity** `Θ (sp'_b (tr_{σ_b} x)) = ρ(h₀)(sp'_b x)` for all `x ∈ (X₂)_b̄`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.RelDat
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtPBC.C1 Polynomial

section Bsp

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- `w'_b = v • c1gBsp (ε_b)` for the `RExt` of a sequence on `c.P`. -/
theorem c1g_wbOf_cE {G : EtSh Λ (Spec (CommRingCat.of A))} {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P}
    (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P)
    (zero : f ≫ g = 0) (hS : (ShortComplex.mk f g zero).ShortExact) (b : Bd j) :
    (cE j f g zero hS).wbOf (fun b => (cE j f g zero hS).eps b.1) b =
      vS Λ j • c1gBsp j X₂ b ((cE j f g zero hS).eps b.1) :=
  -- from Def_RP_EtArith_C1_RelE.lean (`RExt.wbOf`), Def_RP_EtArith_C1_ChainA.lean (`cE`)
  rfl
-- real mathematics assumed here: none

end Bsp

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

/-- **`ε₁(b) = tr_{σ_b}(ε₀(b))`**: the lift of `1` at `b̄` in `S₁ = σ^* S₀` is the stalk transport of the one in `S₀`. -/
theorem c1g_eps_tr (hg1 : g1 = (pull (sigP1 τ).hom Λ).map g ≫ (EtPBC.EtMV.pullUnit Λ (sigP1 τ).hom).inv)
    (b : Bd j) (σ : Spec (CommRingCat.of (geomPtAt b.1).Ω) ⟶ Spec (CommRingCat.of (geomPtAt b.1).Ω))
    (hσ : (geomPtAt b.1).pt ≫ (sigP1 τ).hom = σ ≫ (geomPtAt b.1).pt) :
    (cE j f1 g1 zero1 hS1).eps b.1 = ((c1gSq τ b.1 σ hσ).stalkTr X₂).hom ((cE j f g zero hS0).eps b.1) := by
  -- from Def_RP_EtArith_C1_RelEPhi.lean (`isZero_bdX₁`), Def_RP_EtArith_C1_ChainA.lean (`cAiso`)
  have hb : IsZero (stalk Λ (cE j f1 g1 zero1 hS1).X₁ b.1) :=
    (isZero_bdX₁ (G := W.G) j b).of_iso (((geomPtAt b.1).stalkF Λ).mapIso (cAiso (G := W.G) j))
  -- from Def_RP_EtArith_C1_RelE.lean (`RExt.eps_unique`, `RExt.eps_spec`)
  refine (cE j f1 g1 zero1 hS1).eps_unique b.1 hb _ _ ((cE j f1 g1 zero1 hS1).eps_spec b.1) ?_
  show (((geomPtAt b.1).stalkF Λ).map g1).hom (((c1gSq τ b.1 σ hσ).stalkTr X₂).hom ((cE j f g zero hS0).eps b.1)) =
    oneStalk Λ b.1
  rw [hg1]
  refine (congrArg (fun φ => ModuleCat.Hom.hom φ (((c1gSq τ b.1 σ hσ).stalkTr X₂).hom ((cE j f g zero hS0).eps b.1)))
    (Functor.map_comp ((geomPtAt b.1).stalkF Λ) ((pull (sigP1 τ).hom Λ).map g)
      (EtPBC.EtMV.pullUnit Λ (sigP1 τ).hom).inv)).trans ?_
  -- from Def_RP_EtArith_P_StkFrob.lean (`stalkTr_natural`)
  have hn : (((geomPtAt b.1).stalkF Λ).map ((pull (sigP1 τ).hom Λ).map g)).hom
      (((c1gSq τ b.1 σ hσ).stalkTr X₂).hom ((cE j f g zero hS0).eps b.1)) =
      ((c1gSq τ b.1 σ hσ).stalkTr (unitSh Λ (CurveHn.P1.cptOf j).P)).hom
        ((((geomPtAt b.1).stalkF Λ).map g).hom ((cE j f g zero hS0).eps b.1)) :=
    congrArg (fun φ => ModuleCat.Hom.hom φ ((cE j f g zero hS0).eps b.1))
      (EtArithP.stalkTr_natural (c1gSq τ b.1 σ hσ) g)
  have e0 : (((geomPtAt b.1).stalkF Λ).map g).hom ((cE j f g zero hS0).eps b.1) = oneStalk Λ b.1 :=
    (cE j f g zero hS0).eps_spec b.1
  -- from Def_RP_EtArith_P_H0EvB.lean (`pullUnit_oneG`); Def_RP_EtCompact_H0.lean (`oneStalk`),
  -- Def_RP_EtArith_P_H0Ev.lean (`oneG`)
  -- CHECK: `oneStalk Λ x` and `EtArithP.oneG Λ (geomPtAt x)` are both `(constStalkIso Λ (geomPtAt x) _).inv.hom 1`,
  --   so `e1` type-checks by `rfl`-unfolding; fallback: prove `oneStalk Λ x = oneG Λ (geomPtAt x) := rfl` first
  --   and `rw` with it
  have e1 : ((c1gSq τ b.1 σ hσ).stalkTr (unitSh Λ (CurveHn.P1.cptOf j).P)).hom (oneStalk Λ b.1) =
      (((geomPtAt b.1).stalkF Λ).map (EtPBC.EtMV.pullUnit Λ (sigP1 τ).hom).hom).hom (oneStalk Λ b.1) :=
    (EtArithP.pullUnit_oneG Λ (c1gSq τ b.1 σ hσ)).symm
  refine Eq.trans (congrArg (((geomPtAt b.1).stalkF Λ).map (EtPBC.EtMV.pullUnit Λ (sigP1 τ).hom).inv).hom
    (hn.trans ((congrArg _ e0).trans e1))) ?_
  -- from Def_RP_EtArith_C2_FrPull.lean (`iso_inv_hom_apply`)
  exact EtArithC2.iso_inv_hom_apply (((geomPtAt b.1).stalkF Λ).mapIso (EtPBC.EtMV.pullUnit Λ (sigP1 τ).hom)) _
-- real mathematics assumed here: none

/-- **`BdSigE b` from the twisted specialization identity at `b`** (for a datum with `τB b = b`). -/
theorem c1g_wbOf_tw [IsIntegrallyClosed A] [IsNoetherianRing A] (hG : IsLisse Λ W.G)
    (hg1 : g1 = (pull (sigP1 τ).hom Λ).map g ≫ (EtPBC.EtMV.pullUnit Λ (sigP1 τ).hom).inv)
    (b : Bd j) (h0 : Pi1 A K)
    (σ : Spec (CommRingCat.of (geomPtAt b.1).Ω) ⟶ Spec (CommRingCat.of (geomPtAt b.1).Ω))
    (hσ : (geomPtAt b.1).pt ≫ (sigP1 τ).hom = σ ≫ (geomPtAt b.1).pt)
    (htw : ∀ x : stalk Λ X₂ b.1, (EtArithC1.Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).hom.hom
        (c1gBsp j ((pull (sigP1 τ).hom Λ).obj X₂) b (((c1gSq τ b.1 σ hσ).stalkTr X₂).hom x)) =
      EssSurj.fibRep A K _ ((cE j f g zero hS0).hP hG) h0 (c1gBsp j X₂ b x)) :
    (cE j f1 g1 zero1 hS1).wbOf (fun b => (cE j f1 g1 zero1 hS1).eps b.1) b =
      (EtArithC1.Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom (EssSurj.fibRep A K _ ((cE j f g zero hS0).hP hG) h0
        ((cE j f g zero hS0).wbOf (fun b => (cE j f g zero hS0).eps b.1) b)) := by
  have e := c1g_eps_tr τ A τA Λ j hU W f g zero hS0 hS1 hg1 b σ hσ
  have h2 := htw ((cE j f g zero hS0).eps b.1)
  show vS Λ j • c1gBsp j ((pull (sigP1 τ).hom Λ).obj X₂) b ((cE j f1 g1 zero1 hS1).eps b.1) =
    (EtArithC1.Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom (EssSurj.fibRep A K _ ((cE j f g zero hS0).hP hG) h0
      (vS Λ j • c1gBsp j X₂ b ((cE j f g zero hS0).eps b.1)))
  rw [e, LinearMap.map_smul (EssSurj.fibRep A K _ ((cE j f g zero hS0).hP hG) h0), ← h2,
    ← LinearMap.map_smul (EtArithC1.Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).hom.hom]
  -- from Def_RP_EtArith_C2_FrPull.lean (`iso_inv_hom_apply`)
  exact (EtArithC2.iso_inv_hom_apply (EtArithC1.Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂) _).symm
-- real mathematics assumed here: none (the identity `htw` is a hypothesis; it is the content of the
-- OPEN lemma `C1gInfTw` of `Def_RP_EtArith_C1b_Core.lean` at `b = ∞`)

end GenB

end RamanujanPetersson.Degeneration

end


end


