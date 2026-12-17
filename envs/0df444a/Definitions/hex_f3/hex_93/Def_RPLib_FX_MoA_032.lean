-- Prove2me | Definitions.hex_f3.hex_93.Def_RPLib_FX_MoA_032
-- name    : RPLib_FX_MoA_032
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T08:05:14.790908+00:00
-- url     : https://prove2.me/theorems/f3939637-857b-5d07-8ff6-cc14b75e5fe8
-- title:
--   Katz's fourth-moment reduction, library file 032
-- statement:
--   File 032 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Chb`: S4-MomentA, file 12: one step of the tower `A¹ × ovX d k`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_c9.hex_1c.Def_RPLib_FX_MoA_018
import Definitions.hex_51.hex_f4.Def_RPLib_FX_MoA_031

/-!
# Katz's fourth-moment reduction, library file 032

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Chb`: S4-MomentA, file 12: one step of the tower `A¹ × ovX d k`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Chb =====
section

/-!
# S4-MomentA, file 12: one step of the tower `A¹ × ovX d k`

With `G k = R^1 pr_!(famSh (Fn k) (M k))` on `S` and `R^q = 0` for `q ≠ 1`:
* **`stepK`**: `H^n_c(ovX d k, P_k^*(G k ⊗ H) ⊗ ovW k) ≅ H^(n+1)_c(ovX d (k+1), P_(k+1)^*H ⊗ ovW (k+1))`.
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
/-- **One step of the tower**: the factor `G k = R^1 pr_!(famSh (Fn k) (M k))` is traded for one
more coordinate and one more cohomological degree. -/
def stepK (hM : ∀ k : ℕ, FreeClosedStalks Λ (M k)) (k : ℕ)
    (hv : ∀ q : ℕ, q ≠ 1 →
      IsZero (((A1.cptOver K gS).Rshriek Λ q).obj (famSh Fq K Λ ψ gS (Fn k) (M k))))
    (H : EtSh Λ S) (hH : FreeClosedStalks Λ H) (n : ℕ) :
    hcMod (ovCpt d k) ((pull (ovP d k) Λ).obj
        (((A1.cptOver K gS).Rshriek Λ 1).obj (famSh Fq K Λ ψ gS (Fn k) (M k)) ⊗ H) ⊗
          ovW Fq Λ ψ d Fn M k) n ≅
      hcMod (ovCpt d (k + 1)) ((pull (ovP d (k + 1)) Λ).obj H ⊗ ovW Fq Λ ψ d Fn M (k + 1))
        (n + 1) :=
  haveI : IsNoetherian (ovX d k) := (ov_noeth_loft d k).1
  haveI : LocallyOfFiniteType (ovf d k) := (ov_noeth_loft d k).2
  haveI : IsNoetherian (ovCpt d k).Z := (ovZ_noeth_loft d k).1
  haveI : LocallyOfFiniteType ((ovCpt d k).i ≫ (ovCpt d k).fbar) := (ovZ_noeth_loft d k).2
  haveI : LocallyOfFiniteType (ovP d k ≫ gS) := by rw [ovP_comp]; infer_instance
  hcModIso (ovCpt d k) (chnL Fq K Λ ψ p l hl m hΛ gS (ovf d k) (ovP d k) (ovP_comp d k)
      (Fn k) (M k) H (ovW Fq Λ ψ d Fn M k)) n ≪≫
    stepM K Λ p l hl m hΛ (ovf d k) (ovCpt d k) ((pull (ovP d k) Λ).obj H ⊗ ovW Fq Λ ψ d Fn M k)
      (freeClosed_tens _ _ (EtCupA.freeClosedStalks_pull gS (ovP d k) hH)
        (freeClosed_ovW Fq Λ ψ d Fn M hM k)) _
      (fun q hq => isZero_bcFam Fq K Λ ψ p l hl m hΛ gS (ovf d k) (ovP d k) (ovP_comp d k) q
        (Fn k) (M k) (hv q hq)) n ≪≫
    hcModIso (ovCpt d (k + 1)) (chnR (pullback.snd (A1.toSpecK K) (ovf d k)) (ovP d k)
      (ovP d (k + 1)) (ovP_succ d k) H (ovW Fq Λ ψ d Fn M k) _) (n + 1)

end Chain

end RamanujanPetersson.MomentA

end

end


