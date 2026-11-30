-- Prove2me | Definitions.hex_2d.hex_69.Def_RPLib_FX_EtPBCC3_039
-- name    : RPLib_FX_EtPBCC3_039
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T16:59:23.328615+00:00
-- url     : https://prove2.me/theorems/2d69bd19-5296-54e2-9713-bf2fda284d68
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 039
-- statement:
--   File 039 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_63.hex_07.Def_RPLib_FX_EtPBCC3_038

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 039

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_Tr =====
section

/-!
# S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2

Context: `K` algebraically closed, `l` prime invertible in `K`, `l^m Λ = 0` (`hΛ : ∀ x, l^m • x = 0`, the
`S4-EtPBC-C2` form). The twists are `tw K Λ (l^m) X n` (`Def_RP_EtPBC_C3_Tw`).

* `lpow_cast`, `lpow_succ_cast`, `lpow_ne_zero`: `(l^m : Λ) = 0`, `(l^(m+1) : Λ) = 0`, `(l^m : K) ≠ 0`;
* `zetaL K l hl m`: the chosen primitive `l^m`-th root of unity (`zeta0`); `twTrivL : Λ(n) ≅ Λ` at `zetaL`;
* `A1.hcTwL`: `H^q_c(A^1, Λ(n)) ≃ₗ[Λ] H^q_c(A^1, Λ)`;
* **`A1.nonempty_hc2EquivL`**: `H^2_c(A^1_k, Λ) ≃ₗ[Λ] Λ` (the `Λ`-linear Kummer chain `LinB`, `LinB2`, `LinC`,
  `LinC2`, `LinG`); the named trace `tr` built from it is in `Def_RP_EtPBC_C3_TrL`;
* `A1.hc_unit_eq_zero`, `A1.hc_tw_eq_zero`: `H^q_c(A^1_K, Λ) = H^q_c(A^1_K, Λ(n)) = 0` for `q ≠ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtCompact.CurveHn

universe u

section Num

end Num

section Triv

end Triv

section Hc2

end Hc2

section Van

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include l hl m hΛ in
/-- `H^q_c(A^1_K, Λ) = 0` for `q ≠ 2`. -/
theorem A1.hc_unit_eq_zero (q : ℕ) (hq : q ≠ 2) (e : (A1.cpt K).Hc Λ Set.univ (unitSh Λ (A1 K)) q) : e = 0 := by
  obtain ⟨h0, h1, -, h3⟩ := A1.hc_summary K l hl (m + 1) (lpow_succ_cast l m hΛ) (Nat.succ_pos m)
  rcases q with _ | _ | _ | q
  · exact h0 _
  · exact h1 _
  · exact absurd rfl hq
  · exact h3 q _

end Van

end RamanujanPetersson.EtPBC.C3

end

end


