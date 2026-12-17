-- Prove2me | Definitions.hex_84.hex_aa.Def_RPLib_FX_MoA_027
-- name    : RPLib_FX_MoA_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T06:47:35.28473+00:00
-- url     : https://prove2.me/theorems/84aa01b1-9120-50e2-b8e9-1b68e9a62dbb
-- title:
--   Katz's fourth-moment reduction, library file 027
-- statement:
--   File 027 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_StpJ`: S4-MomentA, file 5: the Leray step for `Φ ⊗ pr^*W`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_07.hex_90.Def_RPLib_FX_MoA_006
import Definitions.hex_f5.hex_de.Def_RPLib_FX_MoA_009
import Definitions.hex_d1.hex_19.Def_RPLib_FX_MoA_026

/-!
# Katz's fourth-moment reduction, library file 027

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_StpJ`: S4-MomentA, file 5: the Leray step for `Φ ⊗ pr^*W`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_StpJ =====
section

/-!
# S4-MomentA, file 5: the Leray step for `Φ ⊗ pr^*W`

**`stepIsoB`**: `H^n_c(d, R^1 pr_!(Φ ⊗ pr^*W)) ≃ₗ H^(n+1)_c(A¹ × d, Φ ⊗ pr^*W)`
(`EtLin.hcLerayEquivL` with the vanishing `stepZero`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C4

section Step

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **The Leray step for the sheaf `Φ ⊗ pr^*W`.** -/
def stepIsoB (d : Cpt gS) [IsNoetherian d.Z] [LocallyOfFiniteType (d.i ≫ d.fbar)] (W : EtSh Λ S)
    (hW : FreeClosedStalks Λ W) (Φ : EtSh Λ (pullback (A1.toSpecK K) gS))
    (hv : ∀ q : ℕ, q ≠ 1 → IsZero (((A1.cptOver K gS).Rshriek Λ q).obj Φ)) (n : ℕ) :
    d.Hc Λ Set.univ (((A1.cptOver K gS).Rshriek Λ 1).obj
        (Φ ⊗ (pull (pullback.snd (A1.toSpecK K) gS) Λ).obj W)) n ≃ₗ[Λ]
      ((A1.cpt K).prod d).Hc Λ Set.univ
        (Φ ⊗ (pull (pullback.snd (A1.toSpecK K) gS) Λ).obj W) (n + 1) :=
  EtLin.hcLerayEquivL (A1.cpt K) d (d.i ≫ d.fbar)
    (fun x hx _ => EtPD2B.good_prZ K Λ p l hl m hΛ d x hx)
    (Φ ⊗ (pull (pullback.snd (A1.toSpecK K) gS) Λ).obj W) 1
    (stepZero K Λ p l hl m hΛ gS W hW Φ 1 hv) n

end Step

end RamanujanPetersson.MomentA

end

end


