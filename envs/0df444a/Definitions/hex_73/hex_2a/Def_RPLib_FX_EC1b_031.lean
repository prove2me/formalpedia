-- Prove2me | Definitions.hex_73.hex_2a.Def_RPLib_FX_EC1b_031
-- name    : RPLib_FX_EC1b_031
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:25:36.415486+00:00
-- url     : https://prove2.me/theorems/732a09dd-2878-5214-94d2-b4f97d0de045
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 031
-- statement:
--   File 031 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1b_RedB`: S4-EtArith-C1b: reduction of (O1) to twisted specialization for `j_* G`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_f9.hex_8c.Def_RPLib_FX_EC1b_013
import Definitions.hex_de.hex_3b.Def_RPLib_FX_EC1b_020

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 031

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1b_RedB`: S4-EtArith-C1b: reduction of (O1) to twisted specialization for `j_* G`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1b_RedB =====
section

/-!
# S4-EtArith-C1b: reduction of (O1) to twisted specialization for `j_* G`

`c1g_red_genH`: for a chart `j : Spec k[X] ⟶ P¹` and a boundary point `b`, `C1gSpTwG j b hUj → C1gInfTwG j b hUj`
(from `c1g_unit_bc`, `stalkTr_natural`, `spHom'_natural` and the definition of `Th`).
`c1g_infTw_of_spTwG`: the case `chartA1 k`, `bInf k`: `C1gSpTwG (chartA1 k) (bInf k) hU → C1gInfTw hU`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth
  RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2
  RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP
  RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]

theorem c1g_red_genH (j : Spec (CommRingCat.of k[X]) ⟶ P1 k) [IsOpenImmersion j] (b : Bd j)
    (hUj : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j) (hsp : C1gSpTwG p Fq k FK φ τ τA τK hs hτ Λ j b hUj) :
    C1gInfTwG p Fq k FK φ τ τA τK hs hτ Λ j b hUj := by
  intro X hX
  obtain ⟨h0, σ, hσ, hstab, htw⟩ := hsp ((res j Λ).obj X) hX
  refine ⟨h0, σ, hσ, hstab, fun x => ?_⟩
  have hn : (((geomPtAt b.1).stalkF Λ).map
        ((pull (sigP1 τ).hom Λ).map ((resAdj j Λ).unit.app X))).hom
        (((c1gSq τ b.1 σ hσ).stalkTr X).hom x) =
      ((c1gSq τ b.1 σ hσ).stalkTr ((push j Λ).obj ((res j Λ).obj X))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app X)).hom x) :=
    congrArg (fun φ => φ.hom x)
      (EtArithP.stalkTr_natural (c1gSq τ b.1 σ hσ) ((resAdj j Λ).unit.app X))
  have hnat : ∀ w, (SpPr.spHom' j b.1 (bd_closed j b) ((res j Λ).obj ((pull (sigP1 τ).hom Λ).obj X))).hom
        ((((geomPtAt b.1).stalkF Λ).map ((push j Λ).map
          ((EtArithC1.resPullSig k[X] τA Λ j (sigP1 τ) hUj).inv.app X))).hom w) =
      (((geomPtAt (genPt k[X])).stalkF Λ).map
          ((EtArithC1.resPullSig k[X] τA Λ j (sigP1 τ) hUj).inv.app X)).hom
        ((SpPr.spHom' j b.1 (bd_closed j b) ((pull (specAut τA).hom Λ).obj ((res j Λ).obj X))).hom w) := fun w =>
    congrArg (fun f => f.hom w) (SpPr.spHom'_natural j b.1 (bd_closed j b)
      ((EtArithC1.resPullSig k[X] τA Λ j (sigP1 τ) hUj).inv.app X))
  have hTh : ∀ v, (EtArithC1.Th k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ j (sigP1 τ) hUj X).hom.hom
      ((((geomPtAt (genPt k[X])).stalkF Λ).map
          ((EtArithC1.resPullSig k[X] τA Λ j (sigP1 τ) hUj).inv.app X)).hom v) =
      (EtArithB1.eG k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ ((res j Λ).obj X)).hom.hom v := fun v =>
    congrArg (fun z => (EtArithB1.eG k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ ((res j Λ).obj X)).hom.hom z)
      (c1g_iso_inv_hom_apply Λ (((geomPtAt (genPt k[X])).stalkF Λ).mapIso
        ((EtArithC1.resPullSig k[X] τA Λ j (sigP1 τ) hUj).app X)).symm v)
  rw [c1gBsp_eqG, c1gBsp_eqG, ← c1g_unit_bc k[X] τA Λ j (sigP1 τ) hUj X]
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [hnat]
  rw [hTh, ← htw]
  refine congrArg _ ?_
  refine congrArg _ ?_
  refine congrArg _ ?_
  exact hn

end RamanujanPetersson.Degeneration

end

end


