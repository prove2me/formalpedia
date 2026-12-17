-- Prove2me | Definitions.hex_56.hex_99.Def_RPLib_FX_MoB_026
-- name    : RPLib_FX_MoB_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:05:05.592438+00:00
-- url     : https://prove2.me/theorems/5699c1c6-e390-554b-a2dc-ee2ad0b7d759
-- title:
--   Katz's fourth-moment reduction, library file 026
-- statement:
--   File 026 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_B_Van5`: S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_7e.hex_4d.Def_RPLib_FX_MoB_015

/-!
# Katz's fourth-moment bound, library file 026

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_B_Van5`: S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_B_Van5 =====
section

/-!
# S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`

For `A^1 × Y ⊆ P^1 × Z_d` (`(A1.cpt K).prod d`, `d` any compactification of `Y` over `K = K̄`):
* `good_prZ`: PBC for `P^1 × Z_d ⟶ Z_d` at the closed points;
* **`hc_eq_zero_of_gt`**: `H^n_c(A^1 × Y, F) = 0` for `n > 4` when every sheaf on `P_d` has `H^q = 0` for `q > 2`
  (vanishing-range Leray, S4-EtArtinVan `H_eq_zero_of_range`, with `R^q pr_! = 0` for `q ≥ 3`).
The instances for `A^2 = An K 2` and `A^1 × A^1` are in `Def_RP_EtPD2_B_Van5A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLeray RamanujanPetersson.EtOrth RamanujanPetersson.EtArtinVan

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Gen

variable {Y : Scheme.{0}} [IsNoetherian Y] {gY : Y ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType gY]
  (d : Cpt gY) [IsNoetherian d.Z] [LocallyOfFiniteType (d.i ≫ d.fbar)]

include p l hl m hΛ in
/-- **`H^n_c(A^1 × Y, F) = 0` for `n > 4`** when sheaves on `P_d` have no cohomology above degree `2`. -/
theorem hc_eq_zero_of_gt (hb : ∀ (M : EtSh Λ d.P) (q : ℕ), 2 < q → ∀ e : H Λ M q, e = 0)
    (F : EtSh Λ (pullback (A1.toSpecK K) gY)) (n : ℕ) (hn : 4 < n)
    (e : ((A1.cpt K).prod d).Hc Λ Set.univ F n) : e = 0 := by
  have h := H_eq_zero_of_range (prodPr (A1.cpt K) d) 2 hb 2 _ (fun q hq => ?_) n hn
    (hcUnivExtEquiv _ F n e)
  · exact (hcUnivExtEquiv _ F n).injective (h.trans (map_zero _).symm)
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
    exact IsZero.of_iso (Functor.map_isZero _ (isZero_rshriek_A1_add_three K Λ p l hl m hΛ gY F q'))
      (keyIso (A1.cpt K) d (d.i ≫ d.fbar) (fun x hx _ => good_prZ K Λ p l hl m hΛ d x hx) (q' + 3) F)

end Gen

end RamanujanPetersson.EtPD2B

end

end


