-- Prove2me | Definitions.hex_46.hex_31.Def_RPLib_FX_MoA_033
-- name    : RPLib_FX_MoA_033
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T08:33:57.864485+00:00
-- url     : https://prove2.me/theorems/4631e33a-7937-52c1-b36b-e5508a53b3db
-- title:
--   Katz's fourth-moment reduction, library file 033
-- statement:
--   File 033 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Chc`: S4-MomentA, file 13: the chain of `r` Leray steps
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_4b.hex_24.Def_RPLib_FX_MoA_002
import Definitions.hex_f3.hex_93.Def_RPLib_FX_MoA_032

/-!
# Katz's fourth-moment reduction, library file 033

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Chc`: S4-MomentA, file 13: the chain of `r` Leray steps
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Chc =====
section

/-!
# S4-MomentA, file 13: the chain of `r` Leray steps

* **`rowG k`** `= R^1 pr_!(L_ψ(Fn k) ⊗ pr_T^*(M k))` on `S`, **`proG r`** `= rowG 0 ⊗ ... ⊗ rowG (r-1)`;
* **`chainK`**: `H^n_c(S, proG r ⊗ H) ≅ H^(n+r)_c(ovX d r, P_r^*H ⊗ ovW r)` -- `r` coordinates traded
  for `r` degrees (for `r = 4`, `A⁶ ⟶ A²` of Katz pp. 29-32).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4

section Chain

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  {gS : S ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType gS] (d : Cpt gS) [IsNoetherian d.Z]
  [LocallyOfFiniteType (d.i ≫ d.fbar)]
  (Fn : ℕ → Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : ℕ → EtSh Λ (A1 K))

include p l hl m hΛ in
/-- **The chain of `r` Leray steps along the tower** `ovX d r ⟶ ... ⟶ ovX d 0 = S`. -/
def chainK (hM : ∀ k : ℕ, FreeClosedStalks Λ (M k))
    (hG : ∀ k : ℕ, FreeClosedStalks Λ (rowG Fq K Λ ψ Fn M k))
    (hv : ∀ k q : ℕ, q ≠ 1 →
      IsZero (((A1.cptOver K gS).Rshriek Λ q).obj (famSh Fq K Λ ψ gS (Fn k) (M k)))) :
    (r : ℕ) → (H : EtSh Λ S) → FreeClosedStalks Λ H → (n : ℕ) →
      hcMod (ovCpt d 0) ((pull (ovP d 0) Λ).obj (proG Fq K Λ ψ Fn M r ⊗ H) ⊗
        ovW Fq Λ ψ d Fn M 0) n ≅
        hcMod (ovCpt d r) ((pull (ovP d r) Λ).obj H ⊗ ovW Fq Λ ψ d Fn M r) (n + r)
  | 0, H, _, n => hcModIso (ovCpt d 0)
      (whiskerRightIso ((pull (ovP d 0) Λ).mapIso (λ_ H)) (ovW Fq Λ ψ d Fn M 0)) n
  | r + 1, H, hH, n =>
      hcModIso (ovCpt d 0) (whiskerRightIso ((pull (ovP d 0) Λ).mapIso (α_ _ _ H))
          (ovW Fq Λ ψ d Fn M 0)) n ≪≫
        chainK hM hG hv r (rowG Fq K Λ ψ Fn M r ⊗ H)
          (freeClosed_tens _ _ (hG r) hH) n ≪≫
        stepK Fq K Λ ψ p l hl m hΛ d Fn M hM r (hv r) H hH (n + r)

end Chain

end RamanujanPetersson.MomentA

end

end


