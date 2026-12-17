-- Prove2me | Definitions.hex_78.hex_36.Def_RPLib_FX_MoB_023
-- name    : RPLib_FX_MoB_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:56:07.232625+00:00
-- url     : https://prove2.me/theorems/78369106-8b79-5f70-8a50-27c13d0b2a68
-- title:
--   Katz's fourth-moment reduction, library file 023
-- statement:
--   File 023 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Sh4b`: S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)` (part 2)
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_fb.hex_5e.Def_RPLib_FX_MoB_017

/-!
# Katz's fourth-moment bound, library file 023

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Sh4b`: S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)` (part 2)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Sh4b =====
section

/-!
# S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)` (part 2)

* `hcSig : H^k_c(A⁴, (σa ≫ σb)_* G) ≃+ H^k_c(A², G)`;
* **`hcPlane : H^k_c(range (σa ≫ σb), W) ≃+ H^k_c(A², (σa ≫ σb)^* W)`**.
-/

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.FourierB RamanujanPetersson.Lisse2D

variable (K : Type) [Field K] [IsAlgClosed K]

variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p]
  [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **`H^k_c` of the plane `range (σa ≫ σb)` is `H^k_c(A², (σa ≫ σb)^* W)`.** -/
def hcPlane (σa : An K 2 ⟶ An K 3) (hσa : σa ≫ An.proj K 2 = 𝟙 _) (σb : An K 3 ⟶ An K 4)
    (hσb : σb ≫ An.proj K 3 = 𝟙 _) (W : EtSh Λ (An K 4)) (k : ℕ) :
    (An.cpt K 4).Hc Λ (Set.range (σa ≫ σb)) W k ≃+
      (An.cpt K 2).Hc Λ Set.univ ((pull (σa ≫ σb) Λ).obj W) k :=
  haveI := isClosedImmersion_sect K 2 σa hσa
  haveI := isClosedImmersion_sect K 3 σb hσb
  (hcCut (An.cpt K 4) _ W k).symm.trans
    ((hcIsoL Λ (An.cpt K 4) (cutRangeIso (σa ≫ σb) W) k).toAddEquiv.trans
      (hcSig K Λ p l hl m hΛ σa hσa σb hσb _ k))

end RamanujanPetersson.MomentB

end

end


