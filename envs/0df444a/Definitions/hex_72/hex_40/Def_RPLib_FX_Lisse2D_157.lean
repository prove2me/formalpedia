-- Prove2me | Definitions.hex_72.hex_40.Def_RPLib_FX_Lisse2D_157
-- name    : RPLib_FX_Lisse2D_157
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:18:53.75314+00:00
-- url     : https://prove2.me/theorems/724066e1-0c3f-5cb8-a319-03502c12a3e5
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 157
-- statement:
--   File 157 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CoreB_Data`: Core B, O3 (L43): degree data for `ℤ[π]` on `Pic⁰(X-bar)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_d6.hex_8d.Def_RPLib_FX_Lisse2D_156

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 157

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CoreB_Data`: Core B, O3 (L43): degree data for `ℤ[π]` on `Pic⁰(X-bar)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CoreB_Data =====
section

/-!
# Core B, O3 (L43): degree data for `ℤ[π]` on `Pic⁰(X-bar)`

* `exists_degreeData`: `∃ gD, Nonempty (DegreeData (piBar0 Fq F Ω hk) gD (ringChar Fq))`.
  Genus `0`: `Pic⁰` is trivial (`Def_RP_CoreB_Triv`). Positive genus: `degreeDataOfQuad` with
  `deg F := degree F(π_J)`, the theta form `formTh` of S4-ThetaCube and the bound `exists_dim_Jac`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open CategoryTheory AlgebraicGeometry
open RamanujanPetersson.JacAlg RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places RamanujanPetersson.ThetaCube

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
/-- **L43.** Degree data for `ℤ[π]` on `Pic⁰(X-bar)`. -/
theorem exists_degreeData : ∃ gD : ℕ, Nonempty (DegreeData (piBar0 Fq F Ω hk) gD (ringChar Fq)) := by
  by_cases hg : genusFK (kbar Fq Ω) (Fbar Fq F Ω) = 0
  · have := subsingleton_PicBar0_of_genus_zero Fq F Ω hk hg
    exact ⟨0, ⟨degreeDataOfSubsingleton _ _⟩⟩
  · obtain ⟨P0, x0, -, hD⟩ := degPoly_D (Nat.pos_of_ne_zero hg)
    obtain ⟨g, hdim, hx⟩ := exists_dim_Jac (kbar Fq Ω) (Fbar Fq F Ω)
    obtain ⟨h1, h2, h3, h4⟩ := hD g hdim (piJ Fq F Ω hk)
    refine ⟨g, ⟨DegPoly.degreeDataOfQuad (piBar0 Fq F Ω hk) g (ringChar Fq) (formTh _ _ g hdim)
      (cD P0 x0 (piJ Fq F Ω hk)) (fun G => IsogDegA.degree (IsogDegB.polyEnd (piJ Fq F Ω hk) G).left)
      (h1 hx) h2 h3 h4 ?_ ?_ ?_⟩⟩
    · intro P Q
      show IsogDegA.degree (IsogDegB.polyEnd (piJ Fq F Ω hk) (P * Q)).left = _
      rw [polyEnd_mul_piJ, IsogDegA.degree_comp_left']
    · intro P
      show IsogDegA.degree (IsogDegB.polyEnd (piJ Fq F Ω hk) P).left = 0 ↔ _
      rw [IsogDegB.degree_eq_zero_iff, (kerPtsEquiv_piJ Fq F Ω hk P).infinite_iff]
      exact Set.infinite_coe_iff
    · intro P hp
      exact degree_polyEnd_piJ Fq F Ω hk P hp

end RamanujanPetersson.CoreB


end


