-- Prove2me | Definitions.hex_bb.hex_eb.Def_RPLib_FX_EC1b_024
-- name    : RPLib_FX_EC1b_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:25:58.066312+00:00
-- url     : https://prove2.me/theorems/bbeb3c5b-7dcb-5d05-b56d-e7a63046e30a
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 024
-- statement:
--   File 024 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_AsmE`: S4-EtArith-C1a, R6 (AsmE): the curve bridge `eA1` on `A¹`
--   * `S4.Def_RP_Degeneration_C1R`: S4-Degeneration, K8a G4a: the Frobenius-compatible curve bridge on `A¹` for every class
--   * `S4.Def_RP_EtArith_C1b_WBd`: S4-Degeneration, C1W 2/11: **the boundary datum on `A¹`** (task part (a))
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_40.hex_43.Def_RPLib_FX_EtCupB_004
import Definitions.hex_8f.hex_d3.Def_RPLib_FX_EC1b_006
import Definitions.hex_cc.hex_c9.Def_RPLib_FX_EC1b_018
import Definitions.hex_60.hex_69.Def_RPLib_FX_EC1b_019
import Definitions.hex_57.hex_d4.Def_RPLib_FX_EC1b_021

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 024

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_AsmE`: S4-EtArith-C1a, R6 (AsmE): the curve bridge `eA1` on `A¹`
* `S4.Def_RP_Degeneration_C1R`: S4-Degeneration, K8a G4a: the Frobenius-compatible curve bridge on `A¹` for every class
* `S4.Def_RP_EtArith_C1b_WBd`: S4-Degeneration, C1W 2/11: **the boundary datum on `A¹`** (task part (a))
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_AsmE =====
section

/-!
# S4-EtArith-C1a, R6 (AsmE): the curve bridge `eA1` on `A¹`

**`eA1`** `: H¹_c(A¹, G) ≃ₗ[Λ] curveH1c q (rhoR ..) (bdryInf 𝔽_q 𝔽_q(T))`: `h1cEquivL`, the cast along
`fibRep = rhoR ∘ phiG` (`rhoR_comp`), then EtPi1Geo's `h1cA1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 Polynomial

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

/-- **The curve bridge on `A¹`**: `H¹_c(A¹_k, G) ≃ₗ[Λ] curveH1c q (rhoR ..) (bdryInf)`. -/
def eA1 : (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ W.G 1 ≃ₗ[Λ]
    CurveCoh.curveH1c (Fintype.card Fq) (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG)
      (CP4a.bdryInf Fq (RatFunc Fq)) :=
  (h1cEquivL (chartA1 k) FK hG {P1.infPt k} (hSA1 k) (hηA1 k)).trans
    ((h1cCast ⊤ (fun b : Bd (chartA1 k) => Inert.inertP1 FK (chartA1 k) b.1)
      (rhoR_comp p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG).symm).trans
      (EtPi1Geo.h1cA1 p Fq k FK (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG)))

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

/-- The pi1-model Frobenius on `curveH1c (rhoR ..)` with boundary data `(τB, hB, hBc)` (RHS of `frob_cls_A1`). -/
def frobA1 (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
    (hBc : ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ Inert.inertP1 FK (chartA1 k) t.1 →
      (hB t)⁻¹ * (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm y * hB t ∈
        Inert.inertP1 FK (chartA1 k) (τB t).1) :
    CurveCoh.curveH1c (Fintype.card Fq) (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG)
        (CP4a.bdryInf Fq (RatFunc Fq)) →ₗ[Λ]
      CurveCoh.curveH1c (Fintype.card Fq) (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG)
        (CP4a.bdryInf Fq (RatFunc Fq)) :=
  CurveCoh.frobH1c (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG)
    (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
    (CP4a.bdryInf Fq (RatFunc Fq)).inertia (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
    (EtArithC1.tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB)
    (compatA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
      (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm (hα_A1 p Fq k FK φ τK hs) τB hB hBc)

end A1

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_EtArith_C1b_WBd =====
section

/-!
# S4-Degeneration, C1W 2/11: **the boundary datum on `A¹`** (task part (a))

`BdryS` of `A¹_{𝔽_q} ⊆ P¹` is the single point `∞` (`bdryS_subsingleton_A1`), so the true boundary permutation
`trueTau` is `tauA1 τB` for every `τB`. We take `τB := id` and solve `hA1 Ψ id hB = trueH` for `hB`:
* `hBofH Ψ τB h0`: the `hB` with `hA1 Ψ τB (hBofH Ψ τB h0) = h0` (`hA1_hBofH`);
* `tauA1_eq_trueTau`; **`frobSpec_A1`**: `FrobSpec bdryInf Ψ (tauA1 id) (hA1 Ψ id (hBA1 Ψ))`;
* **`hBc_A1`**: any `FrobSpec` datum satisfies the source compatibility `hBc` (C1's `compat_conj ∘ compat_tr`
  read backwards, `frobSpec_compat`);
* **`exists_bdryDatum_A1`**: one `(τB, hB)` with `hBc` (for `α = (adPi ..).symm`) and `FrobSpec`.
Nothing here depends on the sheaf: the same `(τB, hB)` serves every Weil sheaf (task trap 1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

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

-- the `Gen` variables of `Def_RP_Degeneration_K8E.lean`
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

-- real mathematics assumed here: none

-- real mathematics assumed here: none

-- real mathematics assumed here: none (`bdryS_subsingleton_A1`, Asm2)

/-- **`FrobSpec` for the datum `(id, hBA1 Ψ)`.** -/
theorem frobSpec_A1 (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) Ψ (EtArithC1.tauA1 p Fq k FK id)
      (hA1 p Fq k FK Ψ id (hBA1 p Fq k FK Ψ)) := by
  -- from Def_RP_Lefschetz_FrobSpec.lean (`FrobSpec`, `frobSpec_true`)
  have e : hA1 p Fq k FK Ψ id (hBA1 p Fq k FK Ψ) = CP4a.trueH (CP4a.bdryInf Fq (RatFunc Fq)) Ψ :=
    hA1_hBofH p Fq k FK Ψ id (CP4a.trueH (CP4a.bdryInf Fq (RatFunc Fq)) Ψ)
  rw [e, tauA1_eq_trueTau p Fq k FK Ψ id]
  exact Lefschetz.frobSpec_true _ _
-- real mathematics assumed here: none (`frobSpec_true`, FrobSpec)

-- real mathematics assumed here: none; `hS : FrobSpec ..` and `hα` are inputs (`hS` is the boundary Frobenius condition, `hBc` its
--   consequence through `frobSpec_compat`; not equivalent)

-- real mathematics assumed here: none (`frobSpec_true`, `frobSpec_compat`, `bdryS_subsingleton_A1`, `hα_A1`: finished library
--   theorems)

end Gen

end RamanujanPetersson.Degeneration

end


end


