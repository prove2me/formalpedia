-- Prove2me | Definitions.hex_e5.hex_a0.Def_RPLib_FX_Lisse2D_158
-- name    : RPLib_FX_Lisse2D_158
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:19:48.210829+00:00
-- url     : https://prove2.me/theorems/e5a05eae-d92e-5706-985e-fceeffca113c
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 158
-- statement:
--   File 158 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CoreB_Div`: Core B, O5 (CB1): `Pic(X̄)[l^∞]` is `l`-divisible
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_72.hex_40.Def_RPLib_FX_Lisse2D_157

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 158

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CoreB_Div`: Core B, O5 (CB1): `Pic(X̄)[l^∞]` is `l`-divisible
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CoreB_Div =====
section

/-!
# Core B, O5 (CB1): `Pic(X̄)[l^∞]` is `l`-divisible

* `not_ringChar_dvd`: `p ∤ l` for a prime `l ∤ q`.
* `torsEquiv`: `Aℓ[l] ≃ Pic⁰(X̄)[l]`.
* `divisible_Aℓ` (CB1): `#Pic⁰(X̄)[l] = l^(2g)` (degree data) and CoreA's `tate_rank_Pic` give divisibility.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.CoreA

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- **CB1.** `A = Pic(X̄)[l^∞]` is `l`-divisible for every prime `l ∤ q`. -/
theorem divisible_Aℓ (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) :
    ∀ y : Aℓ Ω hk l, ∃ z, l • z = y := by
  obtain ⟨gD, ⟨D⟩⟩ := exists_degreeData Fq F Ω hk
  have hg := (zeta_link Fq F Ω hk D).1
  subst hg
  have hT := D.card_tors l (not_ringChar_dvd Fq l hlq)
  obtain ⟨k0, hdiv, b1, hb1, M, -, -, -, -, -, hdivi, hcard, -⟩ := tate_rank_Pic (Ω := Ω) hk l hlq
  exact hdivi.1 (hcard.1 ((Nat.card_congr (torsEquiv Fq F Ω hk l)).trans hT))

end RamanujanPetersson.CoreB


end


