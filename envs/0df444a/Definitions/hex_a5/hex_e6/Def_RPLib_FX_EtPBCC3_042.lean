-- Prove2me | Definitions.hex_a5.hex_e6.Def_RPLib_FX_EtPBCC3_042
-- name    : RPLib_FX_EtPBCC3_042
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T21:11:58.882009+00:00
-- url     : https://prove2.me/theorems/a5e69969-02f4-59e5-be4d-323ad3c9e536
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 042
-- statement:
--   File 042 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_88.hex_ab.Def_RPLib_FX_EtPBCC3_041

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 042

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_AnInd =====
section

/-!
# S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`

By induction through the relative one-row Leray isomorphism `anRelIso` of `S4-EtLeray` (fibres of
`An.projCpt K n = A1.cptOver K (An.toSpecK K n)`: `A1.isZero_rshriek_unit`, `A1.rUnit`), starting from `an1RIso`:

* **`An.isZero_rshriek`**: `R^q pr_! Λ = 0` for `q ≠ 2n + 2` (`pr : A^(n+1)_K ⟶ Spec K`);
* **`An.rTrK n`**: `R^(2n+2) pr_! Λ ≅ Λ`; **`An.rTrTwK n`**: `R^(2n+2) pr_! Λ(n+1) ≅ Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **`R^q (A^(n+1)_K ⟶ Spec K)_! Λ = 0` for `q ≠ 2n + 2`.** -/
theorem An.isZero_rshriek (n : ℕ) : ∀ q : ℕ, q ≠ 2 * n + 2 →
    IsZero (((An.cpt K (n + 1)).Rshriek Λ q).obj (unitSh Λ (An K (n + 1)))) := by
  induction n with
  | zero =>
    intro q hq
    exact (An.isZero_rshriek_proj K Λ p l hl m hΛ 0 q (by simpa using hq)).of_iso (an1RIso K Λ q _)
  | succ n ih =>
    intro q hq
    have hF : ∀ q' : ℕ, q' ≠ 2 → IsZero (((An.projCpt K (n + 1)).Rshriek Λ q').obj
        (unitSh Λ (An K (n + 1 + 1)))) := fun q' hq' => An.isZero_rshriek_proj K Λ p l hl m hΛ (n + 1) q' hq'
    rcases Nat.lt_or_ge q 2 with h | h
    · exact isZero_rshriek_an_lt K Λ p l hl m hΛ (n + 1) _ 2 hF q h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact (ih k (by omega)).of_iso (anRelIso K Λ p l hl m hΛ (n + 1) _ 2 hF k ≪≫
        ((An.cpt K (n + 1)).Rshriek Λ k).mapIso (An.rProj K Λ p l hl m hΛ (n + 1)))

/-- **`R^(2n+2) (A^(n+1)_K ⟶ Spec K)_! Λ ≅ Λ`.** -/
def An.rTrK : (n : ℕ) →
    ((An.cpt K (n + 1)).Rshriek Λ (2 * n + 2)).obj (unitSh Λ (An K (n + 1))) ≅ unitSh Λ (Spec (CommRingCat.of K))
  | 0 => an1RIso K Λ 2 _ ≪≫ An.rProj K Λ p l hl m hΛ 0
  | n + 1 => anRelIso K Λ p l hl m hΛ (n + 1) _ 2
      (fun q' hq' => An.isZero_rshriek_proj K Λ p l hl m hΛ (n + 1) q' hq') (2 * n + 2) ≪≫
      ((An.cpt K (n + 1)).Rshriek Λ (2 * n + 2)).mapIso (An.rProj K Λ p l hl m hΛ (n + 1)) ≪≫ An.rTrK n

end RamanujanPetersson.EtPBC.C3

end

end


