-- Prove2me | Definitions.hex_5e.hex_4e.Def_RPLib_FX_EC1b_022
-- name    : RPLib_FX_EC1b_022
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:57:12.023141+00:00
-- url     : https://prove2.me/theorems/5e4e17f9-b24f-5b7a-9c30-89bc7a03e409
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 022
-- statement:
--   File 022 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_ChainS`: S4-EtArith-C1, R2c (ChainS): the arithmetic Frobenius `arithHc` on extension classes
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
import Definitions.hex_8f.hex_d3.Def_RPLib_FX_EC1b_006
import Definitions.hex_1e.hex_f6.Def_RPLib_FX_EC1b_010

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 022

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_ChainS`: S4-EtArith-C1, R2c (ChainS): the arithmetic Frobenius `arithHc` on extension classes
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_ChainS =====
section

/-!
# S4-EtArith-C1, R2c (ChainS): the arithmetic Frobenius `arithHc` on extension classes

For `d : CptIso c c` and a Weil sheaf `W` on `(X, d.eX)`:
* `trW d W : eP^* (c.ext (cut univ W.G)) ≅ c.ext (cut univ W.G)` (`cutTrIso`, then `W.φ`);
* **`arithHc_cls`**: `arithHc d W 1 [S] = [eP^* S]`, the pulled-back extension with ends identified
  by `trW` and `pullUnit` (classes as `clsH`; proof: the generic `pull3_extClass`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c)

/-- **`arithHc d W 1 [S] = [eP^* S]`** (ends identified by `trW d W` and `pullUnit`). -/
theorem arithHc_cls (W : WeilSh Λ d.eX) {X₂ : EtSh Λ c.P}
    (f : (c.ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ c.P) (zero : f ≫ g = 0)
    (hS : (ShortComplex.mk f g zero).ShortExact) :
    arithHc d W 1 (clsH hS) = clsH (ParNec.shortExact_endMod (hS.map_of_exact (pull d.eP.hom Λ))
      (trW d W) (pullUnit Λ d.eP.hom).symm) :=
  pull3_extClass (pull d.eP.hom Λ) (pullUnit Λ d.eP.hom) (cutTrIso d Λ W.G)
    ((c.ext Λ).mapIso (cutUnivIso (Λ := Λ) ((pull d.eX.hom Λ).obj W.G) ≪≫ W.φ ≪≫
      (cutUnivIso (Λ := Λ) W.G).symm)) hS

end RamanujanPetersson.EtArithC1

end

end


