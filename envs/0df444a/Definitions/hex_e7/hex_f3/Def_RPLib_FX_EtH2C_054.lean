-- Prove2me | Definitions.hex_e7.hex_f3.Def_RPLib_FX_EtH2C_054
-- name    : RPLib_FX_EtH2C_054
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:45:35.083828+00:00
-- url     : https://prove2.me/theorems/e7f3cc15-11b4-5940-83d6-342c9c246ef7
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 054
-- statement:
--   File 054 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
--   * `S4.Def_RP_EtPBC_C3_LinB2`: S4-EtPBC-C3, part 3a': `H^(n+2)(P^1, Λ_{A^1}) ≃ₗ[Λ] H^(n+2)(P^1, Λ)` (Nonempty)
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_bd.hex_e3.Def_RPLib_FX_EtH2C_050
import Definitions.hex_28.hex_eb.Def_RPLib_FX_EtH2C_051

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 054

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
* `S4.Def_RP_EtPBC_C3_LinB2`: S4-EtPBC-C3, part 3a': `H^(n+2)(P^1, Λ_{A^1}) ≃ₗ[Λ] H^(n+2)(P^1, Λ)` (Nonempty)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_A1Kum =====
section

/-!
# S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)

`A = k[X]`, `K = Frac A`, `K_U = maxUnram A K`, `π₁ = Pi1 A K`, `N` invertible in `k`.

* `dvd_ord_of_unram0`: for a UFD `R` and `L ∈ unramSet R K`, an `N`-th root `α ∈ L` of `a ∈ Kˣ` forces
  `N ∣ ord_π(den a) - ord_π(num a)` at every prime `π` (level-`0` form of `EtPi1.dvd_ord_of_unram`).
* `fixed_of_pow_fixed`: if `α ∈ K_U` and `α ^ N ∈ K`, then `α ∈ K` (units of `k[X]` are `N`-th powers, roots of unity
  lie in `k`).
* `hom_eq_zero_A1`, `hom_eq_zero_A1_tors`: every locally constant homomorphism `π₁ → V`, `N • V = 0`, vanishes
  (Kummer: `exists_kchar_eq`; finite image + characters).
* **`A1.subsingleton_h1`**: `H^1(A^1_k, Λ) = 0` when `N • Λ = 0`, `(N : k) ≠ 0` (`h1Equiv`).
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Ord0

end Ord0

section Kum

end Kum

section H1

variable (k : Type) [Field k] [IsAlgClosed k] (K : Type) [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]

/-- **`H^1(A^1_k, Λ) = 0`** for `k` algebraically closed and `N • Λ = 0` with `N` invertible in `k`. -/
theorem A1.subsingleton_h1 {Λ : Type} [CommRing Λ] {N : ℕ} (hN : (N : k) ≠ 0) (hΛ : (N : Λ) = 0) :
    Subsingleton (H Λ (unitSh Λ (Spec (CommRingCat.of k[X]))) 1) := by
  haveI : NeZero N := ⟨fun h => hN (by rw [h, Nat.cast_zero])⟩
  haveI := curveH1_unitSh_subsingleton k (RatFunc k) hN hΛ
  exact (h1Equiv k[X] (RatFunc k) (isLisse_unitSh (Λ := Λ) (X := Spec (CommRingCat.of k[X])))).toEquiv.subsingleton

end H1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinB2 =====
section

/-!
# S4-EtPBC-C3, part 3a': `H^(n+2)(P^1, Λ_{A^1}) ≃ₗ[Λ] H^(n+2)(P^1, Λ)` (Nonempty)

`A1.hcEquivP1` made `Λ`-linear, second half: the excision isomorphism `P1.extO_bijective` through `HmapL`.
One `Nonempty` theorem per file: the kernel check of these linear chains is the cost
(`scratch/kb/kernel_tax_linear_chain_c3.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin

universe u

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- **`H^(n+2)(P^1, Λ_{A^1}) ≃ₗ[Λ] H^(n+2)(P^1, Λ)`** (the excision map `extO`, `Λ`-linear; `A1.hcEquivP1`). -/
theorem P1.nonempty_cutA1EquivL [IsAlgClosed K] (n : ℕ) :
    Nonempty (H Λ (cut Λ (Set.univ ∩ ((chartA1 K).opensRange : Set (P1 K))) (unitSh Λ (P1 K))) (n + 2) ≃ₗ[Λ]
      H Λ (unitSh Λ (P1 K)) (n + 2)) :=
  ⟨(LinearEquiv.ofBijective
      (((HisoL Λ (cutIsoCutWV (unitSh Λ (P1 K)) (wvSet_cut (P1.isLocallyClosed_univ K)))
          (n + 2)).symm.toLinearMap.comp
        (HmapL Λ (excComplex (cutOpen (Set.univ : Set (P1 K)))
          (le_sup_left : cutCompl (Set.univ : Set (P1 K)) ≤ cutCompl Set.univ ⊔ (chartA1 K).opensRange)
          (unitSh Λ (P1 K))).f (n + 2))).comp
        (HisoL Λ (cutIsoCutWV (unitSh Λ (P1 K)) (wvSet_U (P1.isLocallyClosed_univ K) (chartA1 K).opensRange))
          (n + 2)).toLinearMap)
      (P1.extO_bijective K Λ (unitSh Λ (P1 K)) n)).trans (HisoL Λ (cutUnivIso (unitSh Λ (P1 K))) (n + 2))⟩

end RamanujanPetersson.EtPBC.C3

end

end


