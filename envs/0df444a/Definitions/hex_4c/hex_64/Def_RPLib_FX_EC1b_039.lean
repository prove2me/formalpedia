-- Prove2me | Definitions.hex_4c.hex_64.Def_RPLib_FX_EC1b_039
-- name    : RPLib_FX_EC1b_039
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:24:13.338192+00:00
-- url     : https://prove2.me/theorems/4c64ecf6-ac81-5d03-95ef-ebc5dda6e780
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 039
-- statement:
--   File 039 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_AsmF`: S4-EtArith-C1a, R6 (AsmF): the curve bridge on the two extension classes
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_22.hex_8e.Def_RPLib_FX_EC1b_015
import Definitions.hex_f1.hex_e3.Def_RPLib_FX_EC1b_033
import Definitions.hex_af.hex_53.Def_RPLib_FX_EC1b_036

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 039

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_AsmF`: S4-EtArith-C1a, R6 (AsmF): the curve bridge on the two extension classes
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_AsmF =====
section

/-!
# S4-EtArith-C1a, R6 (AsmF): the curve bridge on the two extension classes

**`eA1f_cls0`**: `eA1f (clsH S₀) = h1cA1 (cast (relE (cE S₀)))`; **`eA1f_cls1`**: `eA1f (arA1 (clsH S₀)) =
h1cA1 (cast (relE (cE S₁)))` for the `σ`-transported sequence `S₁` (`hS1A1`).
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

/-- The curve bridge on the arithmetic Frobenius of the class of `S₀` (= the class of `S₁`). -/
theorem eA1f_cls1 {X₂ : EtSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P}
    (f : ((CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂)
    (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf (U := Spec (CommRingCat.of k[X])) (chartA1 k)).P) (zero : f ≫ g = 0)
    (hS0 : (ShortComplex.mk f g zero).ShortExact) :
    eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (arA1 k τ τA Λ hU W (clsH hS0)) =
      EtPi1Geo.h1cA1 p Fq k FK (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG) (h1cCast ⊤ (fun b : Bd (chartA1 k) => Inert.inertP1 FK (chartA1 k) b.1) (rhoR_comp p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG).symm
        ((cE (chartA1 k) (f1A1 k τ τA Λ hU W f) (g1A1 k τ τA Λ hU g) (zero1A1 k τ τA Λ hU W f g zero)
          (hS1A1 k τ τA Λ hU W f g zero hS0)).relE FK hG)) := by
  have e : eA1f p Fq k FK φ hφ τ τA τK hs hτ Λ hU W hG (arA1 k τ τA Λ hU W (clsH hS0)) =
      EtPi1Geo.h1cA1 p Fq k FK (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG) (h1cCast ⊤ (fun b : Bd (chartA1 k) => Inert.inertP1 FK (chartA1 k) b.1) (rhoR_comp p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG).symm (h1cEquivL (chartA1 k) FK hG {P1.infPt k} (hSA1 k) (hηA1 k)
        (arithHc (P1.cptOfSig τ (chartA1 k) (specAut τA) hU) W 1 (clsH hS0)))) := rfl
  exact e.trans (congrArg (fun y => EtPi1Geo.h1cA1 p Fq k FK (rhoR p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG) (h1cCast ⊤ (fun b : Bd (chartA1 k) => Inert.inertP1 FK (chartA1 k) b.1) (rhoR_comp p Fq k FK φ hφ τA τK hs hτ Λ W.G W.φ hG).symm y))
    (((h1cEquivL_apply (chartA1 k) FK hG {P1.infPt k} (hSA1 k) (hηA1 k) _).trans
      (congrArg (h1cEquiv (chartA1 k) FK hG {P1.infPt k} (hSA1 k) (hηA1 k))
        (arithHc_clsA1 k τ τA Λ hU W f g zero hS0))).trans
      (h1cEquiv_cls (chartA1 k) FK hG {P1.infPt k} (hSA1 k) (hηA1 k) _ _ _ (hS1A1 k τ τA Λ hU W f g zero hS0))))

end A1

end RamanujanPetersson.EtArithC1

end


end


