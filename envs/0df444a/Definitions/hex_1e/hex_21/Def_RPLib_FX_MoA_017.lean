-- Prove2me | Definitions.hex_1e.hex_21.Def_RPLib_FX_MoA_017
-- name    : RPLib_FX_MoA_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T05:35:11.339175+00:00
-- url     : https://prove2.me/theorems/1e2135c8-925d-5b01-bb9c-9bf1b8142268
-- title:
--   Katz's fourth-moment reduction, library file 017
-- statement:
--   File 017 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Thw`: S4-MomentA, file 18: the tower in product form
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_f5.hex_de.Def_RPLib_FX_MoA_009
import Definitions.hex_0b.hex_91.Def_RPLib_FX_MoA_015

/-!
# Katz's fourth-moment reduction, library file 017

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Thw`: S4-MomentA, file 18: the tower in product form
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Thw =====
section

/-!
# S4-MomentA, file 18: the tower in product form

**`towerHc`**: `H^n_c(ovX d k, F) ≅ H^n_c(S ×_K A^k, th^*F)` (transport along the compactified
isomorphism `thD d k`), as bundled `Λ`-modules.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

section Tw

variable {K : Type} [Field K] (Λ : Type) [CommRing Λ] {S : Scheme.{0}}
  {gS : S ⟶ Spec (CommRingCat.of K)} (d : Cpt gS)

/-- **The `k`-th floor of the tower in product form.** -/
def towerHc (k : ℕ) (F : EtSh Λ (ovX d k)) (n : ℕ) :
    hcMod (ovCpt d k) F n ≅ hcMod (d.prod (An.cpt K k)) ((pull (th d k) Λ).obj F) n :=
  hcModOf (Lisse2D.hcTrL Λ (thD d k).1 F n)

end Tw

end RamanujanPetersson.MomentA

end

end


