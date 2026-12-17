-- Prove2me | Definitions.hex_af.hex_53.Def_RPLib_FX_EC1b_036
-- name    : RPLib_FX_EC1b_036
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:05:52.825788+00:00
-- url     : https://prove2.me/theorems/af53f051-6171-5f0a-bf3d-6a00629de725
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 036
-- statement:
--   File 036 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_ChainE`: S4-EtArith-C1, R2b'' (ChainE): `h1cEquiv [S] = relE (cE S)` for extensions over `c = P1.cptOf j`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_ab.hex_78.Def_RPLib_FX_EC1b_023
import Definitions.hex_34.hex_7c.Def_RPLib_FX_EC1b_028
import Definitions.hex_f8.hex_f1.Def_RPLib_FX_EC1b_034

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 036

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_ChainE`: S4-EtArith-C1, R2b'' (ChainE): `h1cEquiv [S] = relE (cE S)` for extensions over `c = P1.cptOf j`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_ChainE =====
section

/-!
# S4-EtArith-C1, R2b'' (ChainE): `h1cEquiv [S] = relE (cE S)` for extensions over `c = P1.cptOf j`

* **`h1cEquiv_cls`**: `h1cEquiv [S] = (cE S).relE` for `0 → c.ext (cut univ G) → X₂ → Λ → 0` short exact
  over `c.P` (`hcLsh_cls`, `h1Lsh_cls`, `RHom.relE_eq` along `cAiso`).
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

/-- **`h1cEquiv [S] = (cE S).relE`** for `0 → c.ext (cut univ G) → X₂ → Λ → 0` short exact over `c.P`. -/
theorem h1cEquiv_cls [IsNoetherianRing A] (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P}
    (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P)
    (zero : f ≫ g = 0) (hS0 : (ShortComplex.mk f g zero).ShortExact) :
    h1cEquiv j K hG S hS hη (clsH hS0) = (cE j f g zero hS0).relE K hG :=
  ((congrArg (h1LshEquiv j K hG S hS hη) (hcLsh_cls j f g zero hS0)).trans
    (h1Lsh_cls j K hG S hS hη f g zero hS0)).trans
    (RHom.relE_eq j K hG ⟨(cAiso j).hom, 𝟙 _, comp_id_eq_iso (cBiso j) (lshIso j G) f,
      (Category.id_comp _).trans ((Category.comp_id _).trans (Category.comp_id g)), rfl⟩
      (fun b => isZero_bdX₁ j b))

end RamanujanPetersson.EtArithC1

end

end


