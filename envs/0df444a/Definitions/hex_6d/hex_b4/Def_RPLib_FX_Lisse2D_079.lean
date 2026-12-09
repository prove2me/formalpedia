-- Prove2me | Definitions.hex_6d.hex_b4.Def_RPLib_FX_Lisse2D_079
-- name    : RPLib_FX_Lisse2D_079
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:48:59.019419+00:00
-- url     : https://prove2.me/theorems/6db43da7-625f-5ec4-85f4-51dd752cb8d8
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 079
-- statement:
--   File 079 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
--   * `S4.Def_RP_GOS_C_GOSF2`: S4-GOS-C, part GOSF2: Grothendieck-Ogg-Shafarevich on `𝔸¹`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_22.hex_00.Def_RPLib_FX_Lisse2D_075

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 079

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
* `S4.Def_RP_GOS_C_GOSF2`: S4-GOS-C, part GOSF2: Grothendieck-Ogg-Shafarevich on `𝔸¹`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_GOS_C_RAT =====
section

/-!
# S4-GOS-C, part RAT: the projective line `𝔽_q(x)`

For `F = 𝔽_q(x)`: `Σ_{P | ∞} ord_P(1/x) deg P = 1` (`degS_rat`), so there is exactly one place over `∞`
(`Subsingleton`), of degree one (`deg_PinfR`); `ℓ(0) = 1` (`ellF_zero_rat`); polynomials of degree `≤ k` lie in
`L(k P_∞)` (`le_ellF_DkR`), so Riemann-Roch gives **`genus_rat : g = 0`** and **`chiC_rat : χ_c(𝔸¹) = 1`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places ZetaSB RR CP4a.Hyp2

section RAT

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

/-- The place `∞` of `𝔽_q(x)`. -/
def PinfR : HeightOneSpectrum (Rinf Fq (RatFunc Fq)) := (nonempty_infPlace Fq (RatFunc Fq)).some

theorem deg_PinfR : Places.deg Fq (PinfR Fq) = 1 := (ord_deg_rat Fq _).2

theorem sum_deg_rat : ∑ R : HeightOneSpectrum (Rinf Fq (RatFunc Fq)), (Places.deg Fq R : ℤ) = 1 := by
  rw [Fintype.sum_subsingleton _ (PinfR Fq), deg_PinfR, Nat.cast_one]

theorem constField_rat : constField Fq (RatFunc Fq) = ⊥ :=
  constField_eq_bot_of_deg_one Fq (RatFunc Fq) (P := Sum.inr (PinfR Fq))
    (by rw [Place.deg_inr]; exact deg_PinfR Fq)

/-- The divisor `k P_∞`. -/
abbrev DkR (k : ℕ) : Places.Divisor Fq (RatFunc Fq) := Finsupp.single (Sum.inr (PinfR Fq)) (k : ℤ)

theorem deg_DkR (k : ℕ) : (DkR Fq k).deg = k := by
  rw [Places.Divisor.deg_single, Place.deg_inr, deg_PinfR, Nat.cast_one, mul_one]

/-- `deg a ≤ k ↦ a`, into `𝔽_q(x)`. -/
def polyLin (k : ℕ) : degreeLT Fq (k + 1) →ₗ[Fq] RatFunc Fq :=
  (IsScalarTower.toAlgHom Fq Fq[X] (RatFunc Fq)).toLinearMap ∘ₗ (degreeLT Fq (k + 1)).subtype

theorem polyLin_injective (k : ℕ) : Function.Injective (polyLin Fq k) :=
  (IsFractionRing.injective Fq[X] (RatFunc Fq)).comp Subtype.val_injective

end RAT

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_C_GOSF2 =====
section

/-!
# S4-GOS-C, part GOSF2: Grothendieck-Ogg-Shafarevich on `𝔸¹`

`K = 𝔽_q(x)`, `M_f/K` the trivialising cover with group `G ≅ Gf`, `τ` a representation of `Gf` on a finite
`ℤ/l`-module `M` (`l ∤ q`). From `gos_int`, `χ = h²_c - h¹_c` (`chi_eq_h2c_sub_h1c`), `|I_Q| Sw_Q = Σ_j ...`
(`card_mul_swanQ`), the places over `∞` being conjugate (one place of `K` over `∞`) and
`Σ_Q deg Q |I_Q| = |G|` (`χ_c(𝔸¹) = 1`, `chiC_rat`):
**`gos_A1`**: `h²_c(M) - h¹_c(M) = dim M - Sw_{Q₀}(M)` for any place `Q₀ | ∞` of `M_f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue Lefschetz

section GOSF2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p]
variable [Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))] [DecidableEq (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))] {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf] [IsGalois (RatFunc Fq) Mf] {Gf : Type} [Group Gf] [Fintype Gf]

/-- `Σ_{Q | ∞} deg Q |I_Q| = |G|` over `𝔽_q(x)`. -/
theorem sum_deg_card_inertia_rat :
    letI := actRinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
    ∑ Q : HeightOneSpectrum (Rinf Fq Mf), (Places.deg Fq Q : ℚ) * Nat.card (Q.asIdeal.inertia
      (Mf ≃ₐ[RatFunc Fq] Mf)) = Nat.card (Mf ≃ₐ[RatFunc Fq] Mf) := by
  letI := actRinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
  have h := sum_card_inertia_deg_all Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
  rw [sum_deg_rat, mul_one] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun Q _ => mul_comm _ _

end GOSF2

end

end RamanujanPetersson.GOS


end


