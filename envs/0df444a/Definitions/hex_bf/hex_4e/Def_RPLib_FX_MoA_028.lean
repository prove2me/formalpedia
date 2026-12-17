-- Prove2me | Definitions.hex_bf.hex_4e.Def_RPLib_FX_MoA_028
-- name    : RPLib_FX_MoA_028
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T06:48:53.107214+00:00
-- url     : https://prove2.me/theorems/bf4efe09-1889-564a-a68e-2a99cf6097ea
-- title:
--   Katz's fourth-moment reduction, library file 028
-- statement:
--   File 028 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Olr`: S4-MomentA, file 22: the second Leray `A² × A⁴ ⟶ A⁴`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_cc.hex_4d.Def_RPLib_FX_MoA_021
import Definitions.hex_d1.hex_19.Def_RPLib_FX_MoA_026

/-!
# Katz's fourth-moment reduction, library file 028

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Olr`: S4-MomentA, file 22: the second Leray `A² × A⁴ ⟶ A⁴`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Olr =====
section

/-!
# S4-MomentA, file 22: the second Leray `A² × A⁴ ⟶ A⁴`

**`lerayTwo`**: `H^m_c(A⁴, R^4 pr_!(L_ψ(lin2 a1 a2) ⊗ pr₂^*W)) ≅ H^(m+4)_c(A² × A⁴, L_ψ(lin2 a1 a2) ⊗ pr₂^*W)`
(as bundled modules), the rows `q ≠ 4` vanishing by `rowZero`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4

section Ler

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (hψ : ∃ a, IsUnit (ψ a - 1))
  (a1 a2 : Γ(An K 4, ⊤))

/-- **The second Leray**, bundled. -/
def lerayTwo (W : EtSh Λ (An K 4)) (hW : FreeClosedStalks Λ W) (n : ℕ) :
    hcMod (An.cpt K 4) ((((An.cpt K 2).baseChange (An.toSpecK K 4)).Rshriek Λ 4).obj
        (orthF Fq K Λ ψ a1 a2 W)) n ≅
      hcMod ((An.cpt K 2).prod (An.cpt K 4)) (orthF Fq K Λ ψ a1 a2 W) (n + 4) :=
  haveI : IsProper (An.cpt K 4).fbar := (C2.isTower_An K 3).isProper
  hcModOf (EtLin.hcLerayEquivL (An.cpt K 2) (An.cpt K 4) ((An.cpt K 4).i ≫ (An.cpt K 4).fbar)
    (fun x hx _ => good_an24 K Λ p l hl m hΛ x hx) (orthF Fq K Λ ψ a1 a2 W) 4
    (orthF_zero Fq K Λ ψ p l hl m hΛ hψ a1 a2 W hW) n)

end Ler

end RamanujanPetersson.MomentA

end

end


