-- Prove2me | Definitions.hex_fa.hex_2d.Def_RPLib_FX_MoA_025
-- name    : RPLib_FX_MoA_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T06:42:34.021069+00:00
-- url     : https://prove2.me/theorems/fa2d423d-be81-5ab7-83af-e8d4a5085ef2
-- title:
--   Katz's fourth-moment reduction, library file 025
-- statement:
--   File 025 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Orw`: S4-MomentA, file 21: the `R^4` row of the second Leray (Fourier orthogonality with coefficients)
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_01.hex_20.Def_RPLib_FX_MoA_023

/-!
# Katz's fourth-moment reduction, library file 025

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Orw`: S4-MomentA, file 21: the `R^4` row of the second Leray (Fourier orthogonality with coefficients)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Orw =====
section

/-!
# S4-MomentA, file 21: the `R^4` row of the second Leray (Fourier orthogonality with coefficients)

For `W` on `S` with free closed stalks and `c = A²_S ⟶ S`:
* **`rowZero`**: `R^q c_!(L_ψ(a1·T1 + a2·T2) ⊗ pr₂^*W) = 0` for `q ≠ 4`;
* **`rowIso`**: `R^4 c_!(L_ψ(a1·T1 + a2·T2) ⊗ pr₂^*W) ≅ iV_*(iV^*W)` (`V = V(a1, a2)`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4

section Row

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

variable (hψ : ∃ a, IsUnit (ψ a - 1)) (a1 a2 : Γ(S, ⊤))

variable {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ S) [IsClosedImmersion iV]
  [LocallyOfFiniteType (iV ≫ gS)] (hV1 : iV.appTop.hom a1 = 0) (hV2 : iV.appTop.hom a2 = 0)
  (hV : ∀ x : S, IsClosed ({x} : Set S) → x ∉ Set.range iV → x ∈ S.basicOpen a1 ∨ x ∈ S.basicOpen a2)

/-- **The `R^4` row**: `R^4 c_!(L_ψ(a1·T1 + a2·T2) ⊗ pr₂^*W) ≅ iV_*(iV^*W)`. -/
def rowIso (W : EtSh Λ S) (hW : FreeClosedStalks Λ W) :
    (((An.cpt K 2).baseChange gS).Rshriek Λ 4).obj
        (Lpsi Fq Λ ψ _ (ι2 K gS Fq) (lin2 K gS a1 a2) ⊗
          (pull (pullback.snd (An.toSpecK K 2) gS) Λ).obj W) ≅
      (push iV Λ).obj ((pull iV Λ).obj W) :=
  haveI := isIso_projCell_closed gS iV W (unitSh Λ V)
  (rowProj K Λ p l hl m hΛ gS W hW 4 _).symm ≪≫
    whiskerRightIso (p8IsoTwo Fq K Λ ψ p l hl m hΛ gS hψ a1 a2 iV hV1 hV2 hV) W ≪≫
    asIso ((projCell Λ iV W).app (unitSh Λ V)) ≪≫
    (push iV Λ).mapIso (λ_ _)

end Row

end RamanujanPetersson.MomentA

end

end


