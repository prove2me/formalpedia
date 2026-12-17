-- Prove2me | Definitions.hex_ab.hex_78.Def_RPLib_FX_EC1b_023
-- name    : RPLib_FX_EC1b_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:50:44.009484+00:00
-- url     : https://prove2.me/theorems/ab781619-11c6-5264-8d0f-d50197e0ce7b
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 023
-- statement:
--   File 023 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_ChainA`: S4-EtArith-C1, R2b (ChainA): `hcLshEquiv` on extension classes over `c = P1.cptOf j`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_92.hex_e6.Def_RPLib_FX_EC1b_004
import Definitions.hex_14.hex_ea.Def_RPLib_FX_EC1b_005
import Definitions.hex_8f.hex_d3.Def_RPLib_FX_EC1b_006

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 023

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_ChainA`: S4-EtArith-C1, R2b (ChainA): `hcLshEquiv` on extension classes over `c = P1.cptOf j`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_ChainA =====
section

/-!
# S4-EtArith-C1, R2b (ChainA): `hcLshEquiv` on extension classes over `c = P1.cptOf j`

* `cBiso : c.ext (cut univ G) ≅ j_! G` (`pushId`, `cutUnivIso`), `cAiso := cBiso ≪≫ lshIso`
  (`≅ j_! j^* j_* G`);
* `cE`: the `RExt` of a short exact `0 → c.ext (cut univ G) → X₂ → Λ → 0` over `c.P`;
* **`hcLsh_cls`**: `hcLshEquiv [S] = [S ∘ cBiso]` (classes as `clsH`; proof: the generic `cls2_gen`).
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

/-- **`hcLshEquiv [S] = [S ∘ cBiso]`** for `0 → c.ext (cut univ G) → X₂ → Λ → 0` short exact over `c.P`. -/
theorem hcLsh_cls {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P}
    (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P)
    (zero : f ≫ g = 0) (hS0 : (ShortComplex.mk f g zero).ShortExact) :
    CurveHn.P1.hcLshEquiv j G 1 (clsH hS0) = clsH (ParNec.shortExact_endMod hS0 (cBiso j) (Iso.refl _)) :=
  cls2_gen (closedH Λ (CurveHn.P1.cptOf j).i _ 1) _ (closedH_id _) ((lsh j Λ).mapIso (cutUnivIso G)) (cBiso j)
    rfl hS0

end RamanujanPetersson.EtArithC1

end

end


