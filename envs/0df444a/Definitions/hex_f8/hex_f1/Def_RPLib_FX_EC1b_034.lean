-- Prove2me | Definitions.hex_f8.hex_f1.Def_RPLib_FX_EC1b_034
-- name    : RPLib_FX_EC1b_034
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:32:39.325634+00:00
-- url     : https://prove2.me/theorems/f8f1f2c3-013f-5578-af20-07f39003dc73
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 034
-- statement:
--   File 034 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_ChainH`: S4-EtArith-C1, R2b' (ChainH): `h1LshEquiv` on extension classes over `c = P1.cptOf j`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_83.hex_50.Def_RPLib_FX_EC1b_029

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 034

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_ChainH`: S4-EtArith-C1, R2b' (ChainH): `h1LshEquiv` on extension classes over `c = P1.cptOf j`
-/

set_option autoImplicit false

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

/-- `h1LshEquiv [S ∘ cBiso] = relE (mkE (S ∘ cBiso ∘ lshIso))` for `0 → c.ext (cut univ G) → X₂ → Λ → 0`. -/
theorem h1Lsh_cls [IsNoetherianRing A] (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P}
    (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P)
    (zero : f ≫ g = 0) (hS0 : (ShortComplex.mk f g zero).ShortExact) :
    h1LshEquiv j K hG S hS hη (clsH (ParNec.shortExact_endMod hS0 (cBiso j) (Iso.refl _))) =
      (mkE j ((lshIso j G).inv ≫ (cBiso j).inv ≫ f) ((g ≫ (Iso.refl _).hom) ≫ (Iso.refl _).hom) _
        (ParNec.shortExact_endMod (ParNec.shortExact_endMod hS0 (cBiso j) (Iso.refl _)) (lshIso j G)
          (Iso.refl _))).relE K hG :=
  cls3_gen (lshIso j G) (PhiHom j K hG) (phi_bijective j K hG S hS hη) _ (PhiHom_eq_relE j K hG _ _ _ _)

end RamanujanPetersson.EtArithC1

end

end


