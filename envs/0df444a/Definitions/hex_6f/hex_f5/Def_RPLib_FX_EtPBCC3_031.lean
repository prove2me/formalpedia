-- Prove2me | Definitions.hex_6f.hex_f5.Def_RPLib_FX_EtPBCC3_031
-- name    : RPLib_FX_EtPBCC3_031
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T14:49:56.144486+00:00
-- url     : https://prove2.me/theorems/6ff5991e-9960-5e1f-91a7-7655864281a9
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 031
-- statement:
--   File 031 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1H2`: S4-EtCompact: `H^2(P^1, Λ) ≃ Λ` and `H^2_c(A^1, Λ) ≃ Λ` (O8c, file M6)
--   * `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_dc.hex_1d.Def_RPLib_FX_EtP1_25
import Definitions.hex_ed.hex_c9.Def_RPLib_FX_EtPBCC3_017
import Definitions.hex_b5.hex_66.Def_RPLib_FX_EtPBCC3_027
import Definitions.hex_d8.hex_3d.Def_RPLib_FX_EtPBCC3_028
import Definitions.hex_76.hex_e1.Def_RPLib_FX_EtPBCC3_029

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 031

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1H2`: S4-EtCompact: `H^2(P^1, Λ) ≃ Λ` and `H^2_c(A^1, Λ) ≃ Λ` (O8c, file M6)
* `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1H2 =====
section

/-!
# S4-EtCompact: `H^2(P^1, Λ) ≃ Λ` and `H^2_c(A^1, Λ) ≃ Λ` (O8c, file M6)

`k` algebraically closed, `l` prime invertible in `k`, `lⁿ • Λ = 0` (`n > 0`).

* `A1.subsingleton_h2`: `H^2(A^1, Λ) = 0` (`H2Pid.H_A1_two_eq_zero`);
* **`P1.nonempty_h2Equiv`**: `H^2(P^1, Λ) ≃+ Λ` (Mayer-Vietoris `P1.h2EquivGm` + `Gm.nonempty_h1Equiv`);
* **`A1.nonempty_hc2Equiv`**: `H^2_c(A^1, Λ) ≃+ Λ` (`A1.hcEquivP1`).
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {l n : ℕ} [Fact l.Prime]

/-- **`H^2_c(A^1_k, Λ) ≃ Λ`.** -/
theorem A1.nonempty_hc2Equiv (hn : 0 < n) (hl : (l : k) ≠ 0) (hΛ : ((l ^ n : ℕ) : Λ) = 0) :
    Nonempty ((A1.cpt k).Hc Λ Set.univ (unitSh Λ (A1 k)) 2 ≃+ Λ) := by
  obtain ⟨e⟩ := P1.nonempty_h2Equiv k hn hl hΛ
  exact ⟨(A1.hcEquivP1 k Λ 0).trans e⟩

end RamanujanPetersson.EtCompact

end

end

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

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {l n : ℕ} [Fact l.Prime]

/-- **`H^2_c(A^1_k, Λ) ≃ₗ[Λ] Λ`** (`A1.nonempty_hc2Equiv`, `Λ`-linear). -/
theorem A1.nonempty_hc2EquivL (hn : 0 < n) (hl : (l : k) ≠ 0) (hΛ : ((l ^ n : ℕ) : Λ) = 0) :
    Nonempty ((A1.cpt k).Hc Λ Set.univ (unitSh Λ (A1 k)) 2 ≃ₗ[Λ] Λ) := by
  have hN : ((l ^ n : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hl
  have h1 : Subsingleton (H Λ (unitSh Λ (A1 k)) 1) := A1.subsingleton_h1 k hN hΛ
  have h2 : Subsingleton (H Λ (unitSh Λ (A1 k)) 2) := A1.subsingleton_h2 k hl hΛ
  obtain ⟨e1⟩ := A1.nonempty_hcEquivCutL k Λ 0
  obtain ⟨e2⟩ := P1.nonempty_cutA1EquivL k Λ 0
  obtain ⟨e3⟩ := P1.nonempty_h2EquivExtL k Λ h1 h2
  obtain ⟨e4⟩ := P1.nonempty_extGmL k Λ
  obtain ⟨e⟩ := Gm.nonempty_h1EquivL k hn hl hΛ
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans e)))⟩

end Hc2

section Van

end Van

end RamanujanPetersson.EtPBC.C3

end

end


