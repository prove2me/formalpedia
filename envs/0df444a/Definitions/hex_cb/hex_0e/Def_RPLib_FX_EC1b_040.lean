-- Prove2me | Definitions.hex_cb.hex_0e.Def_RPLib_FX_EC1b_040
-- name    : RPLib_FX_EC1b_040
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:47:12.919911+00:00
-- url     : https://prove2.me/theorems/cb0e94f7-7b75-5d9a-a7b9-a6b7ee420df4
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 040
-- statement:
--   File 040 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_AsmA1`: S4-EtArith-C1a, R6 (AsmA1): Frobenius compatibility of the curve bridge on `A¹` (boundary as `BdSigE`)
--   * `S4.Def_RP_Degeneration_C1R`: S4-Degeneration, K8a G4a: the Frobenius-compatible curve bridge on `A¹` for every class
--   * `S4.Def_RP_EtArith_C1b_Cor`: S4-Degeneration, C1G 8/15: **the curve bridge on `A¹` is Frobenius-compatible** (consumer forms)
--   * `S4.Def_RP_EtArith_C1b_CorA1`: (split from Def_RP_EtArith_C1b_Cor.lean for the 60 user-s cap)
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_a5.hex_6a.Def_RPLib_FX_EC1b_025
import Definitions.hex_3c.hex_da.Def_RPLib_FX_EC1b_030
import Definitions.hex_fc.hex_ee.Def_RPLib_FX_EC1b_038
import Definitions.hex_4c.hex_64.Def_RPLib_FX_EC1b_039

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 040

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_AsmA1`: S4-EtArith-C1a, R6 (AsmA1): Frobenius compatibility of the curve bridge on `A¹` (boundary as `BdSigE`)
* `S4.Def_RP_Degeneration_C1R`: S4-Degeneration, K8a G4a: the Frobenius-compatible curve bridge on `A¹` for every class
* `S4.Def_RP_EtArith_C1b_Cor`: S4-Degeneration, C1G 8/15: **the curve bridge on `A¹` is Frobenius-compatible** (consumer forms)
* `S4.Def_RP_EtArith_C1b_CorA1`: (split from Def_RP_EtArith_C1b_Cor.lean for the 60 user-s cap)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_AsmA1 =====
section

/-!
# S4-EtArith-C1a, R6 (AsmA1): Frobenius compatibility of the curve bridge on `A¹` (boundary as `BdSigE`)

**`frob_cls_A1`**: for every extension class `x = [0 → X₁ → X₂ → Λ → 0]` whose boundary lifts satisfy `BdSigE`
(`hBd`, for the transported sequence `hS1A1`) for boundary data `(τ_B, h_B)` compatible with the inertia (`hBc`),
`eA1f (arA1 x) = frobH1c (rhoR ..) Ψ (tauA1, hA1) (eA1f x)` with `Ψ = pi1Congr φ` (CurveCoh's Frobenius);
`eA1f = eA1` and `arA1 = arithHc .. W 1` definitionally (AsmW).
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

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
  (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G)

/-- **Frobenius compatibility of the curve bridge on `A¹`** (boundary transport as the hypothesis `hBd`). -/
theorem frob_cls_A1 {X₂ : EtSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P}
    (f : ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂)
    (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P) (zero : f ≫ g = 0)
    (hS0 : (ShortComplex.mk f g zero).ShortExact)
    (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
    (hBd : BdSigE τ k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) hU W f g zero hS0
      (hS1A1 k τ τA Λ hU W f g zero hS0) hG τB hB)
    (hBc : ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ Inert.inertP1 FK (chartA1 k) t.1 →
      (hB t)⁻¹ * (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm y * hB t ∈
        Inert.inertP1 FK (chartA1 k) (τB t).1) :
    eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG
        (arA1 k τ τA Λ hU W (clsH hS0)) =
      CurveCoh.frobH1c (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG)
        (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
        (CP4a.bdryInf Fq (RatFunc Fq)).inertia (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
        (tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB)
        (compatA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
          (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm (hα_A1 p Fq k FK φ τK hs) τB hB hBc)
        (eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (clsH hS0)) := by
  have hR1 := relE_sig τ k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) hU W f g zero hS0
    (hS1A1 k τ τA Λ hU W f g zero hS0) hG
  have hR2 := hR1 rfl τB hB
  have hR3 := hR2 hBd (bInf k)
  obtain ⟨hmem, hrel⟩ := hR3
  have hT : twP (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm
      (psiW τ k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) hU W) (EssSurj.fibRep k[X] FK W.G hG) τB hB =
      twP (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm
        (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ))
        ((rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG).comp (EtPi1Geo.phiG p Fq k FK)) τB hB := by
    have e1 : psiW τ k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) hU W =
        rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) :=
      (psiW_eq τ k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) hU W).trans
        (rhoR_Psi p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG).symm
    exact congrArg₂ (fun ψ ρ => twP (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm ψ ρ τB hB) e1
      (rhoR_comp p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG).symm
  have hA := asm_gen2 _ (rhoR_comp p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG).symm _
    (CurveCoh.frobH1c (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG)
        (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
        (CP4a.bdryInf Fq (RatFunc Fq)).inertia (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
        (tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB)
        (compatA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
          (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm (hα_A1 p Fq k FK φ τK hs) τB hB hBc)) _ _ hT
    (fun q hq hq' => h1cA1_twP p Fq k FK (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG)
      (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm
      (hα_A1 p Fq k FK φ τK hs) τB hB hBc q hq hq') ((cE (chartA1 k) f g zero hS0).relE FK hG) _ _ _ hmem hrel rfl
  exact (eA1f_cls1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG f g zero hS0).trans (hA.trans (congrArg
    (CurveCoh.frobH1c (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG)
        (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
        (CP4a.bdryInf Fq (RatFunc Fq)).inertia (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
        (tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB)
        (compatA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
          (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm (hα_A1 p Fq k FK φ τK hs) τB hB hBc)) (eA1f_cls0 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG f g zero hS0).symm))

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_Degeneration_C1R =====
section

/-!
# S4-Degeneration, K8a G4a: the Frobenius-compatible curve bridge on `A¹` for every class

* **`frobA1`**: the pi1-model Frobenius `frobH1c (rhoR ..) .. (compatA1 .. hBc)` of S4-EtArith-C1's `frob_cls_A1`;
* **`frobBr_of_bd`**: if the boundary lifts of EVERY extension `0 → j_!G → X₂ → Λ → 0` satisfy `BdSigE`
  (the boundary sigma-transport, still a hypothesis: C1b), then `eA1f (arA1 y) = frobA1 (eA1f y)` for every
  `y ∈ H¹_c(A¹, G)` (every class is an extension class: `exists_ses_extClass`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg
  RamanujanPetersson.EtCompact.RelDat Polynomial

section Gen

universe u

end Gen

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
  (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G)

/-- **Frobenius compatibility of the `A¹` curve bridge on all of `H¹_c`**, given `BdSigE` for every extension. -/
theorem frobBr_of_bd (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
    (hBc : ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ Inert.inertP1 FK (chartA1 k) t.1 →
      (hB t)⁻¹ * (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm y * hB t ∈
        Inert.inertP1 FK (chartA1 k) (τB t).1)
    (hBd : ∀ {X₂ : EtSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P}
      (f : ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂)
      (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P) (zero : f ≫ g = 0)
      (hS0 : (ShortComplex.mk f g zero).ShortExact),
      BdSigE τ k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) hU W f g zero hS0
        (hS1A1 k τ τA Λ hU W f g zero hS0) hG τB hB)
    (y : (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ W.G 1) :
    eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (arA1 k τ τA Λ hU W y) =
      frobA1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG τB hB hBc (eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG y) := by
  exact forall_clsH (fun y => eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (arA1 k τ τA Λ hU W y) =
      frobA1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG τB hB hBc (eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG y))
    (fun f g zero hS => frob_cls_A1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG f g zero hS τB hB
      (hBd f g zero hS) hBc) y

end A1

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtArith_C1b_Cor =====
section

/-!
# S4-Degeneration, C1G 8/15: **the curve bridge on `A¹` is Frobenius-compatible** (consumer forms)

`frobBr_of_bd` (Def_RP_Degeneration_C1R) with its hypothesis `hBd` discharged by `bdAllA1_of_frobSpec`:
* **`frobBr_of_frobSpec`**: for any `(τB, hB)` with `hBc` and `FrobSpec`, `eA1f (arA1 y) = frobA1 .. hBc (eA1f y)`
  for every `y ∈ H¹_c(A¹, G)`;
* `frobBr_of_frobSpec'`: the same with `hBc` produced from `FrobSpec` by 035's `hBc_A1`;
* `frobBr_A1`: there is a boundary datum (035's `exists_bdryDatum_A1`) for which this holds.
All three hold for EVERY lisse Weil sheaf `W` (no `I_∞`-invariants hypothesis) and carry the OPEN core (O1) openly.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg
  RamanujanPetersson.EtCompact.RelDat Polynomial

section A1

-- the `A1` variables of `Def_RP_Degeneration_C1R.lean`
variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
  (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G)

/-- **`frobBr_of_bd` with `hBd` discharged**: only `hφ`, `hBc`, `hspec` (and the OPEN core (O1)) are left. -/
theorem frobBr_of_frobSpec (hcore : C1gInfTw p Fq k FK φ τ τA τK hs hτ Λ hU)
    (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
    (hBc : ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ Inert.inertP1 FK (chartA1 k) t.1 →
      (hB t)⁻¹ * (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm y * hB t ∈
        Inert.inertP1 FK (chartA1 k) (τB t).1)
    (hspec : Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
      (EtArithC1.tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB))
    (y : (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ W.G 1) :
    eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (arA1 k τ τA Λ hU W y) =
      frobA1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG τB hB hBc (eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG y) :=
  -- from Def_RP_Degeneration_C1R.lean (`frobBr_of_bd`), Def_RP_EtArith_C1b_Main.lean (`bdAllA1_of_frobSpec`)
  frobBr_of_bd p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG τB hB hBc
    (fun f g zero hS0 => bdAllA1_of_frobSpec p Fq k FK φ τ τA τK hs hτ Λ hU W hG hcore τB hB hspec f g zero hS0) y
-- real mathematics assumed here: `hcore` = OPEN (O1) `C1gInfTw` (not equivalent to the conclusion); `hBc`, `hspec`
-- are the boundary-datum hypotheses of the task

end A1

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_CorA1 =====
section

/-! (split from Def_RP_EtArith_C1b_Cor.lean for the 60 user-s cap)

# S4-Degeneration, C1G 8/15: **the curve bridge on `A¹` is Frobenius-compatible** (consumer forms)

`frobBr_of_bd` (Def_RP_Degeneration_C1R) with its hypothesis `hBd` discharged by `bdAllA1_of_frobSpec`:
* **`frobBr_of_frobSpec`**: for any `(τB, hB)` with `hBc` and `FrobSpec`, `eA1f (arA1 y) = frobA1 .. hBc (eA1f y)`
  for every `y ∈ H¹_c(A¹, G)`;
* `frobBr_of_frobSpec'`: the same with `hBc` produced from `FrobSpec` by 035's `hBc_A1`;
* `frobBr_A1`: there is a boundary datum (035's `exists_bdryDatum_A1`) for which this holds.
All three hold for EVERY lisse Weil sheaf `W` (no `I_∞`-invariants hypothesis) and carry the OPEN core (O1) openly.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg
  RamanujanPetersson.EtCompact.RelDat Polynomial

section A1

-- the `A1` variables of `Def_RP_Degeneration_C1R.lean`
variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
  (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G)

/-- **A boundary datum for which the `A¹` curve bridge is Frobenius-compatible on all of `H¹_c`.** -/
theorem frobBr_A1 (hcore : C1gInfTw p Fq k FK φ τ τA τK hs hτ Λ hU) :
    ∃ (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
      (hBc : ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ Inert.inertP1 FK (chartA1 k) t.1 →
        (hB t)⁻¹ * (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm y * hB t ∈
          Inert.inertP1 FK (chartA1 k) (τB t).1),
      Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
          (EtArithC1.tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB) ∧
        ∀ y : (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ W.G 1,
          eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (arA1 k τ τA Λ hU W y) =
            frobA1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG τB hB hBc
              (eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG y) := by
  -- from Def_RP_EtArith_C1b_WBd.lean (TASK_035: `exists_bdryDatum_A1`)
  -- the datum `(id, hBA1 Ψ)` of `exists_bdryDatum_A1`, given explicitly (an `obtain` times out on the `∃`)
  have hspec := frobSpec_A1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
  have hBc := hBc_A1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm
    (hα_A1 p Fq k FK φ τK hs) id (hBA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)) hspec
  exact ⟨id, hBA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ), hBc, hspec,
    frobBr_of_frobSpec p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG hcore id _ hBc hspec⟩
-- real mathematics assumed here: `hcore` = OPEN (O1) `C1gInfTw`; the datum comes from TASK_035
-- (`exists_bdryDatum_A1`, finished there)

end A1

end RamanujanPetersson.Degeneration

end


end


