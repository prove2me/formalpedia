-- Prove2me | Definitions.hex_e4.hex_a2.Def_RPLib_FX_MoB_024
-- name    : RPLib_FX_MoB_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:03:45.745052+00:00
-- url     : https://prove2.me/theorems/e4a24bcc-7be9-5570-91dd-82b13740975a
-- title:
--   Katz's fourth-moment reduction, library file 024
-- statement:
--   File 024 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Pz0`: S4-MomentB, item 6b (B6, characteristic 2): `H^k_c` of the plane `Z₀ = {(a,a,b,b)}`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_fb.hex_5e.Def_RPLib_FX_MoB_017

/-!
# Katz's fourth-moment bound, library file 024

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Pz0`: S4-MomentB, item 6b (B6, characteristic 2): `H^k_c` of the plane `Z₀ = {(a,a,b,b)}`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Pz0 =====
section

/-!
# S4-MomentB, item 6b (B6, characteristic 2): `H^k_c` of the plane `Z₀ = {(a,a,b,b)}`

* `pushInvIso : e⁻¹_* H ≅ e^* H` for an isomorphism `e`;
* **`hcPlane0 : H^k_c(range sig0, W) ≃+ H^k_c(A², sig0^* W)`** (via `τ` and `hcSig` for `sig2`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.FourierB RamanujanPetersson.Lisse2D RamanujanPetersson.EtPBC.C1

universe u

variable (K : Type) [Field K] [IsAlgClosed K]

variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p]
  [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **`H^k_c` of the plane `Z₀ = range sig0` is `H^k_c(A², sig0^* W)`.** -/
def hcPlane0 (W : EtSh Λ (An K 4)) (k : ℕ) :
    (An.cpt K 4).Hc Λ (Set.range (sig0 K)) W k ≃+
      (An.cpt K 2).Hc Λ Set.univ ((pull (sig0 K) Λ).obj W) k :=
  haveI := isClosedImmersion_sect K 2 (s20 K) (addC_proj K 2 _ _)
  haveI := isClosedImmersion_sect K 3 (s31 K) (addC_proj K 3 _ _)
  (hcCut (An.cpt K 4) _ W k).symm.trans
    ((hcIsoL Λ (An.cpt K 4) (cutRangeIso (sig0 K) W) k).toAddEquiv.trans
    ((hcIsoL Λ (An.cpt K 4) ((pushCompIso Λ (sig2 K) (tau K).eX.inv).app
        ((pull (sig0 K) Λ).obj W)).symm k).toAddEquiv.trans
    ((hcIsoL Λ (An.cpt K 4) (pushInvIso (tau K).eX
        ((push (sig2 K) Λ).obj ((pull (sig0 K) Λ).obj W))) k).toAddEquiv.trans
    ((hcTrL Λ (tau K) _ k).symm.toAddEquiv.trans
      (hcSig K Λ p l hl m hΛ (s20 K) (addC_proj K 2 _ _) (s31 K) (addC_proj K 3 _ _) _ k)))))

end RamanujanPetersson.MomentB

end

end


