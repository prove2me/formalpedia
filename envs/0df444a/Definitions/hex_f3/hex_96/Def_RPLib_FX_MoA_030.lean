-- Prove2me | Definitions.hex_f3.hex_96.Def_RPLib_FX_MoA_030
-- name    : RPLib_FX_MoA_030
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T08:12:51.285585+00:00
-- url     : https://prove2.me/theorems/f3960483-0bc1-59e7-8284-d772bc6f459c
-- title:
--   Katz's fourth-moment reduction, library file 030
-- statement:
--   File 030 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Orth`: S4-MomentA, file 23: the second Leray and Fourier orthogonality on the top floor
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_1e.hex_21.Def_RPLib_FX_MoA_017
import Definitions.hex_fa.hex_2d.Def_RPLib_FX_MoA_025
import Definitions.hex_bf.hex_4e.Def_RPLib_FX_MoA_028

/-!
# Katz's fourth-moment reduction, library file 030

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Orth`: S4-MomentA, file 23: the second Leray and Fourier orthogonality on the top floor
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Orth =====
section

/-!
# S4-MomentA, file 23: the second Leray and Fourier orthogonality on the top floor

**`orthIso`**: for the family `Fn j = famFn (P j) (Q j) (R j) T1A T2A` over `S = A²`,
`H^(m+4)_c(ovX 4, ovW 4) ≅ H^m_c(A⁴, iV_* iV^*(L_ψ(anSum P 4) ⊗ anExt 4))`, where
`iV : V ⟶ A⁴` is the closed subscheme `V(anSum Q 4, anSum R 4)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtOrth

section Orth

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (hψ : ∃ a, IsUnit (ψ a - 1)) (P Q R : ℕ → K[X])
  (M : ℕ → EtSh Λ (A1 K)) (hM : ∀ k : ℕ, FreeClosedStalks Λ (M k))

variable {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ An K 4) [IsClosedImmersion iV]
  [LocallyOfFiniteType (iV ≫ An.toSpecK K 4)] (hV1 : iV.appTop.hom (anSum K Q 4) = 0)
  (hV2 : iV.appTop.hom (anSum K R 4) = 0)
  (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
    x ∈ (An K 4).basicOpen (anSum K Q 4) ∨ x ∈ (An K 4).basicOpen (anSum K R 4))

/-- **Second Leray + orthogonality on the top floor of the tower.** -/
def orthIso (n : ℕ) :
    hcMod (ovCpt (An.cpt K 2) 4)
        (ovW Fq Λ ψ (An.cpt K 2) (fun j => famFn K (An.toSpecK K 2) (P j) (Q j) (R j) (T1A K) (T2A K))
          M 4) (n + 4) ≅
      hcMod (An.cpt K 4) ((push iV Λ).obj ((pull iV Λ).obj (coefW Fq K Λ ψ P M 4))) n :=
  towerHc Λ (An.cpt K 2) 4 _ (n + 4) ≪≫
    hcModIso _ (coefIso Fq K Λ ψ (An.cpt K 2) P Q R M 4) (n + 4) ≪≫
    (lerayTwo Fq K Λ ψ p l hl m hΛ hψ (anSum K Q 4) (anSum K R 4) _
      (freeClosed_coefW Fq K Λ ψ P M hM 4) n).symm ≪≫
    hcModIso _ (rowIso Fq K Λ ψ p l hl m hΛ (An.toSpecK K 4) hψ (anSum K Q 4) (anSum K R 4) iV hV1 hV2 hV
      _ (freeClosed_coefW Fq K Λ ψ P M hM 4)) n

end Orth

end RamanujanPetersson.MomentA

end

end


