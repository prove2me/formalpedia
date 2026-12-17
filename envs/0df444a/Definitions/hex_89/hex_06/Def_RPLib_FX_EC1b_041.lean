-- Prove2me | Definitions.hex_89.hex_06.Def_RPLib_FX_EC1b_041
-- name    : RPLib_FX_EC1b_041
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:59:33.627705+00:00
-- url     : https://prove2.me/theorems/890677f9-2c50-5959-b04f-133111d1c65d
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 041
-- statement:
--   File 041 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1b_S5F`: S4-EtArith-C1b DONE on `A¹`: the boundary sigma-transport and the `A¹` curve bridge, unconditionally
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_81.hex_57.Def_RPLib_FX_EC1b_035
import Definitions.hex_cb.hex_0e.Def_RPLib_FX_EC1b_040

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 041

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1b_S5F`: S4-EtArith-C1b DONE on `A¹`: the boundary sigma-transport and the `A¹` curve bridge, unconditionally
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1b_S5F =====
section

/-!
# S4-EtArith-C1b DONE on `A¹`: the boundary sigma-transport and the `A¹` curve bridge, unconditionally

(O1) `C1gInfTw` is proved (`c1g_infTw`, Def_RP_EtArith_C1b_S5), so the consumer forms lose `hcore`:
* **`bdAllA1_uncond`**: every boundary datum `(τB, hB)` with `FrobSpec` satisfies `BdAllA1` (`BdSigE` for every
  extension `0 → j_!W.G → X₂ → Λ → 0`);
* **`frobBr_A1_uncond`**: there is a boundary datum with `hBc` and `FrobSpec` for which
  `eA1f (arA1 y) = frobA1 (eA1f y)` for every `y ∈ H¹_c(A¹, W.G)` (the form S4-Degeneration consumes).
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

/-- **The `A¹` curve bridge is Frobenius-compatible**, unconditionally. -/
theorem frobBr_A1_uncond :
    ∃ (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
      (hBc : ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ Inert.inertP1 FK (chartA1 k) t.1 →
        (hB t)⁻¹ * (adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm y * hB t ∈
          Inert.inertP1 FK (chartA1 k) (τB t).1),
      Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
          (EtArithC1.tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB) ∧
        ∀ y : (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).Hc Λ Set.univ W.G 1,
          eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (arA1 k τ τA Λ hU W y) =
            frobA1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG τB hB hBc
              (eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG y) :=
  frobBr_A1 p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (c1g_infTw p Fq k FK φ τ τA τK hs hτ Λ hU)

end A1

end RamanujanPetersson.Degeneration

end


end


