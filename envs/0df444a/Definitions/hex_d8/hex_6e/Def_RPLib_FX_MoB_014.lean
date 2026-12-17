-- Prove2me | Definitions.hex_d8.hex_6e.Def_RPLib_FX_MoB_014
-- name    : RPLib_FX_MoB_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:49:32.527859+00:00
-- url     : https://prove2.me/theorems/d86e4d3c-9a19-5538-a184-ceeaf7edf092
-- title:
--   Katz's fourth-moment reduction, library file 014
-- statement:
--   File 014 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Hb`: S4-MomentB, item 6b (B2): `H^q_c(A^1 ×_K Spec K, Λ ⊗ pr₁^* G) ≃ₗ[Λ] H^q_c(A¹_K, G)`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_49.hex_85.Def_RPLib_FX_MoA_003

/-!
# Katz's fourth-moment bound, library file 014

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Hb`: S4-MomentB, item 6b (B2): `H^q_c(A^1 ×_K Spec K, Λ ⊗ pr₁^* G) ≃ₗ[Λ] H^q_c(A¹_K, G)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Hb =====
section

/-!
# S4-MomentB, item 6b (B2): `H^q_c(A^1 ×_K Spec K, Λ ⊗ pr₁^* G) ≃ₗ[Λ] H^q_c(A¹_K, G)`

* **`hcAn1PullL`** (`An.cpt K 1 = A1.cpt K × pt`, `MomentA.prodPt`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]

/-- **`H^q_c(An K 1, Λ ⊗ pr₁^* G) ≃ₗ[Λ] H^q_c(A¹_K, G)`** (`An.cpt K 1 = A1.cpt K × pt`). -/
def hcAn1PullL (G : EtSh Λ (A1 K)) (q : ℕ) :
    (An.cpt K 1).Hc Λ Set.univ
        (unitSh Λ (An K 1) ⊗ (pull (pullback.fst (A1.toSpecK K) (An.toSpecK K 0)) Λ).obj G) q ≃ₗ[Λ]
      (A1.cpt K).Hc Λ Set.univ G q :=
  (Lisse2D.hcIsoL Λ (An.cpt K 1) (λ_ _) q).trans
    (Lisse2D.hcTrL Λ (MomentA.prodPt (A1.cpt K)) G q).symm

end RamanujanPetersson.MomentB

end

end


