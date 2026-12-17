-- Prove2me | Definitions.hex_37.hex_73.Def_RPLib_FX_MoA_016
-- name    : RPLib_FX_MoA_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:54:59.24578+00:00
-- url     : https://prove2.me/theorems/37730aa0-8388-5a4b-bd55-1f7b25cab20f
-- title:
--   Katz's fourth-moment reduction, library file 016
-- statement:
--   File 016 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_AnHc`: S4-EtPBC-C3, part 13: `H^q_c(A^(n+1)_K, Λ(n+1))`
--   * `S4.Def_RP_FourierA_P8Ab2`: S4-FourierA, part 7b: **P8 absolute on `A^2`**: `H^*_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` for `(c1, c2) ≠ 0`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_f0.hex_72.Def_RPLib_FX_FourB_004
import Definitions.hex_34.hex_72.Def_RPLib_FX_MoA_004
import Definitions.hex_07.hex_90.Def_RPLib_FX_MoA_006

/-!
# Katz's fourth-moment reduction, library file 016

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_AnHc`: S4-EtPBC-C3, part 13: `H^q_c(A^(n+1)_K, Λ(n+1))`
* `S4.Def_RP_FourierA_P8Ab2`: S4-FourierA, part 7b: **P8 absolute on `A^2`**: `H^*_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` for `(c1, c2) ≠ 0`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_AnHc =====
section

/-!
# S4-EtPBC-C3, part 13: `H^q_c(A^(n+1)_K, Λ(n+1))`

`H^q_c(A^(n+1)_K, F) ≃ₗ (R^q pr_! F)_s` at the geometric point of `Spec K` (`nonempty_stalkFibL`,
`nonempty_hcFibL`, the tower `isTower_An`), then part 11:

* **`An.hc_eq_zero`**, **`An.hc_tw_eq_zero`**: `H^q_c(A^(n+1)_K, Λ) = H^q_c(A^(n+1)_K, Λ(k)) = 0`, `q ≠ 2n + 2`;
* **`An.nonempty_hcEquivL`**: `H^(2n+2)_c(A^(n+1)_K, Λ(n+1)) ≃ₗ[Λ] Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLin

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **`H^q_c(A^(n+1)_K, Λ) = 0` for `q ≠ 2n + 2`.** -/
theorem An.hc_eq_zero (n q : ℕ) (hq : q ≠ 2 * n + 2)
    (e : (An.cpt K (n + 1)).Hc Λ Set.univ (unitSh Λ (An K (n + 1))) q) : e = 0 := by
  obtain ⟨e1⟩ := nonempty_stalkFibL (An.cpt K (n + 1)) (geomPtAt (specPt K))
    (IsTower.good K Λ p l hl m hΛ (𝟙 _) (geomPtAt (specPt K)) (isTower_An K n)) (unitSh Λ (An K (n + 1))) q
  obtain ⟨e2⟩ := nonempty_hcFibL (An.cpt K (n + 1)) (geomPtAt (specPt K)) (unitSh Λ (An K (n + 1))) q
  have := ModuleCat.subsingleton_of_isZero
    (Functor.map_isZero ((geomPtAt (specPt K)).stalkF Λ) (An.isZero_rshriek K Λ p l hl m hΛ n q hq))
  apply (e1.trans e2).symm.injective
  exact Subsingleton.elim _ _

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_FourierA_P8Ab2 =====
section

/-!
# S4-FourierA, part 7b: **P8 absolute on `A^2`**: `H^*_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` for `(c1, c2) ≠ 0`

* **`subsingleton_hc_an2`**: `H^k_c(A^2, L_psi(c1·T1 + c2·T2)) = 0` for `(c1, c2) ≠ 0` (one-row Leray along
  `A^2 ⟶ A^1` with P8 `n = 1` and `r2LpsiLift`);
* `subsingleton_hc_an2_zero`: `H^k_c(A^2, L_psi(0)) = 0` for `k ≠ 4`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C3

section An

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

variable (hψ : ∃ a, IsUnit (ψ a - 1))

omit [Algebra.IsAlgebraic Fq K] in
include p hl hΛ in
/-- `H^k_c(A^2, L_psi(0·T1 + 0·T2)) = 0` for `k ≠ 4`. -/
theorem subsingleton_hc_an2_zero (k : ℕ) (hk : k ≠ 4) :
    Subsingleton ((An.cpt K 2).Hc Λ Set.univ (kerA2 Fq K Λ ψ 0 0) k) := by
  have e : kerA2 Fq K Λ ψ 0 0 ≅ unitSh Λ (An K 2) :=
    lpsiCongr Fq Λ ψ rfl (by
      simp only [map_zero]
      exact (congrArg (fun z => linP K (An.toSpecK K 1) z 0) (linP_zero_zero K (An.toSpecK K 0))).trans
        (linP_zero_zero K (An.toSpecK K 1))) ≪≫ zeroIso Fq Λ ψ _ _
  refine ⟨fun a b => (hcIso Λ (An.cpt K 2) e k).injective ?_⟩
  rw [An.hc_eq_zero K Λ p l hl m hΛ 1 k hk (hcIso Λ (An.cpt K 2) e k a),
    An.hc_eq_zero K Λ p l hl m hΛ 1 k hk (hcIso Λ (An.cpt K 2) e k b)]

end An

end RamanujanPetersson.FourierA

end

end


