-- Prove2me | Definitions.hex_e1.hex_77.Def_RPLib_FX_Lisse2D_145
-- name    : RPLib_FX_Lisse2D_145
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:29:35.114466+00:00
-- url     : https://prove2.me/theorems/e177be4b-dfc3-5cbb-8192-e603ec354a5a
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 145
-- statement:
--   File 145 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_ThetaSquare_Codim`: Unit S4-ThetaSquare, file Codim: `Θ` is a prime Weil divisor (`coheight (zTheta P0) = 1`)
--   * `S4.Def_RP_ThetaSquare_Sep`: Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)
--   * `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
--   * `S4.Def_RP_ThetaSquare_Mult2`: Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)
--   * `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
--   * `S4.Def_RP_ThetaSquare_Curve5`: Unit S4-ThetaSquare, file Curve5: the pull-back `D_e` as a divisor, and the curve-level square (T4c (C), T5)
--   * `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
--   * `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
--   * `S4.Def_RP_ThetaCube_Deg`: S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor
--   * `S4.Def_RP_ThetaCube_Cover`: S4-ThetaCube, file Cover (D-A, rest): the line test on `X1^n`
--   * `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
--   * `S4.Def_RP_ThetaCube_Sym`: S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`
--   * `S4.Def_RP_ThetaCube_Surj`: S4-ThetaCube, file Surj (D-C2): a surjection from `X1^n` detects Weil divisors by lines
--   * `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
--   * `S4.Def_RP_ThetaCube_Cof`: S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
--   * `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
--   * `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
--   * `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
--   * `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
--   * `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
--   * `S4.Def_RP_ThetaCube_TrNe`: S4-ThetaCube, file TrNe (D-C1, part 6): the open `ψ_S⁻¹ VJ` is nonempty
--   * `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
--   * `S4.Def_RP_ThetaCube_GrB`: S4-ThetaCube, file GrB (D-C1, part 8): the Gram matrix on `J^3`
--   * `S4.Def_RP_ThetaCube_Surj3`: S4-ThetaCube, file Surj3 (D-C1, part 10): `Φ3 : X1^n ⟶ J^3` is surjective and dominant
--   * `S4.Def_RP_JacFrob_Mor`: S4-JacFrob, part Mor: the morphism `J ⟶ J` induced by an endomorphism of `S_g`
--   * `S4.Def_RP_JacFrob_MorE`: S4-JacFrob, part MorE: `mor φ hφ` on `D(φ u0)` and its uniqueness
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_ea.hex_ac.Def_RPLib_FX_Lisse2D_144

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 145

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_ThetaSquare_Codim`: Unit S4-ThetaSquare, file Codim: `Θ` is a prime Weil divisor (`coheight (zTheta P0) = 1`)
* `S4.Def_RP_ThetaSquare_Sep`: Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)
* `S4.Def_RP_ThetaSquare_ThetaX0`: Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`
* `S4.Def_RP_ThetaSquare_Mult2`: Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)
* `S4.Def_RP_ThetaSquare_Curve1`: Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)
* `S4.Def_RP_ThetaSquare_Curve5`: Unit S4-ThetaSquare, file Curve5: the pull-back `D_e` as a divisor, and the curve-level square (T4c (C), T5)
* `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
* `S4.Def_RP_ThetaSquare_Curve9`: Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)
* `S4.Def_RP_ThetaCube_Deg`: S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor
* `S4.Def_RP_ThetaCube_Cover`: S4-ThetaCube, file Cover (D-A, rest): the line test on `X1^n`
* `S4.Def_RP_ThetaCube_CubeZ`: S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`
* `S4.Def_RP_ThetaCube_Sym`: S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`
* `S4.Def_RP_ThetaCube_Surj`: S4-ThetaCube, file Surj (D-C2): a surjection from `X1^n` detects Weil divisors by lines
* `S4.Def_RP_ThetaCube_Slice`: S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `S4.Def_RP_ThetaCube_Cof`: S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
* `S4.Def_RP_ThetaCube_NZ`: S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
* `S4.Def_RP_ThetaCube_Maps`: S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
* `S4.Def_RP_ThetaCube_Test`: S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
* `S4.Def_RP_ThetaCube_Good`: S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `S4.Def_RP_ThetaCube_Asm1`: S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `S4.Def_RP_ThetaCube_TrNe`: S4-ThetaCube, file TrNe (D-C1, part 6): the open `ψ_S⁻¹ VJ` is nonempty
* `S4.Def_RP_ThetaCube_GrA`: S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `S4.Def_RP_ThetaCube_GrB`: S4-ThetaCube, file GrB (D-C1, part 8): the Gram matrix on `J^3`
* `S4.Def_RP_ThetaCube_Surj3`: S4-ThetaCube, file Surj3 (D-C1, part 10): `Φ3 : X1^n ⟶ J^3` is surjective and dominant
* `S4.Def_RP_JacFrob_Mor`: S4-JacFrob, part Mor: the morphism `J ⟶ J` induced by an endomorphism of `S_g`
* `S4.Def_RP_JacFrob_MorE`: S4-JacFrob, part MorE: `mor φ hφ` on `D(φ u0)` and its uniqueness
-/

set_option autoImplicit false

-- ===== S4.Def_RP_ThetaSquare_Codim =====
section

/-!
# Unit S4-ThetaSquare, file Codim: `Θ` is a prime Weil divisor (`coheight (zTheta P0) = 1`)

`coheight_zTheta_le_one` (Krull on the chart `X0 = Spec LawRing`): pick a chart point `y0`, one of its points `φ0`
and `u = x - x(φ0) ∈ Rfin` (nonzero: `exists_pool`), `N = Nm(u) ∈ LawRing`; a minimal prime `q` of `(N)` has height
`≤ 1` (Krull's principal ideal theorem). Every closed point `A'` of `V(N)` contains a zero `φ` of `u`, so
`jX0 A' - c_φ ∈ W` (`mem_transl_W`); `V(N)` is closed in the Jacobson `X0` and the finite union of the translates
`W + c_φ` is closed, so `jX0 q` lies in one of them, whence `coheight zTheta ≤ coheight (jX0 q) = ht q ≤ 1`.
`theta_mem_weilDivisors`: with `one_le_coheight_zTheta`, `Θ ∈ weilDivisors J`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section Codim

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

theorem theta_mem_weilDivisors (hg : 0 < genusFK K F) : Theta P0 ∈ weilDivisors (Jac K F).left := by
  intro z hz
  rw [Theta_apply] at hz
  split_ifs at hz with h
  · rw [h]; exact coheight_zTheta P0 hg
  · exact absurd rfl hz

end Codim

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Sep =====
section

/-!
# Unit S4-ThetaSquare, file Sep: inputs of `IntersectC.inum_pos` for `Θ` (L42)

* **`eq_one_of_stab`**: a `K`-point `c` of `J` with `W(K) · c ⊆ W` is `1` (Riemann's theorem `mem_W_iff` and the
  divisor form `mem_PrincK_of_stab`);
* `hsep_W`: translates of `W` separate `K`-points: for `b ≠ b'` some `a` has `b a ∈ W`, `b' a ∉ W`;
* `support_effI_Theta`: the support of the ideal sheaf `effI Θ` is `W`; `support_effI_Theta_ne_top`;
* **`hsep_Theta`**: the `hsep` hypothesis of `inum_pos` for `D = Θ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors
open RamanujanPetersson.IntersectC

universe u

section Sep

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- The support of the ideal sheaf of `Θ` is `W`. -/
theorem support_effI_Theta : ((effI (Theta P0)).support : Set (Jac K F).left) = W P0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, hxz⟩ := mem_support_effI (Theta P0) (finite_support_Theta P0) hx
    rw [Theta_apply] at hz
    split_ifs at hz with h
    · rw [← closure_zTheta P0, ← h]
      exact hxz
    · exact absurd hz (lt_irrefl 0)
  · intro hx
    have hz := mem_support_effI_of_pos (Theta P0) (finite_support_Theta P0) (z := zTheta P0)
      (by rw [Theta_apply, if_pos rfl]; exact one_pos)
    rw [← closure_zTheta P0] at hx
    exact closure_minimal (Set.singleton_subset_iff.2 hz) (effI (Theta P0)).support.isClosed hx

theorem support_effI_Theta_ne_top (hg : 0 < genusFK K F) : (effI (Theta P0)).support ≠ ⊤ := by
  have : IsLocallyNoetherian (Jac K F).left := LocallyOfFiniteType.isLocallyNoetherian (Jac K F).hom
  exact support_effI_ne_top (Theta P0) (theta_mem_weilDivisors P0 hg) (finite_support_Theta P0)

/-- **The `hsep` input of `IntersectC.inum_pos` for `D = Θ`.** -/
theorem hsep_Theta (hg : 0 < genusFK K F) :
    ∀ b b' : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, b ≠ b' → ∃ a,
      pt (Jac K F) (b * a) ∈ ((effI (Theta P0)).support : Set (Jac K F).left) ∧
        pt (Jac K F) (b' * a) ∉ ((effI (Theta P0)).support : Set (Jac K F).left) := by
  rw [support_effI_Theta]
  exact hsep_W P0 hg

end Sep

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_ThetaX0 =====
section

/-!
# Unit S4-ThetaSquare, file ThetaX0: `Θ` on the translated chart `τ_d = t_d ∘ jX0 : X0 → J`

* `pullback_openImm`: the pull-back of a Weil divisor along an open immersion is its restriction;
* `tauX d`, an open immersion, dominant; `pullback_tauX_apply`: `τ_d^* Θ` is the indicator of `τ_d⁻¹ (zTheta)`;
* `exists_eta`: if `τ_d y ∈ W`, then `zTheta = τ_d η'` for some `η' ⤳ y`;
* `exists_sep`: finitely many `K`-points of `Rfin` off a finite set `S` are common zeros of an `s` that has no zero on `S`;
* `normS_mem_eta` (the upper-bound input of the plus-curve trick): if `φ(t) = 0` and some chart point `A` contains `φ`
  but no other zero of `t`, then `Nm(t)` vanishes at the point `η'` with `τ_{c_φ⁻¹} η' = zTheta`. Proof: a minimal prime
  `q ⊆ m_A` of `(Nm t)` has height `≤ 1` (Krull); every closed point of `V(Nm t)` contains a zero of `t`, so it lies on
  `τ⁻¹ W` (if that zero is `φ`, `mem_transl_W`) or on `V(Nm s)` (`s` vanishing at the other zeros, none on `A`); by
  Jacobson `q ∈ τ⁻¹ W`, and `coheight zTheta = 1` forces `τ q = zTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section General

open CategoryTheory AlgebraicGeometry

end General

section ThetaX0

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- `τ_d^* Θ` is the indicator of the point over `zTheta`. -/
theorem pullback_tauX_apply (hg : 0 < genusFK K F) (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (z : X0 K F) :
    JacDivisors.pullback (tauX d) (Theta P0) z = if tauX d z = zTheta P0 then 1 else 0 := by
  rw [pullback_openImm (tauX d) (theta_mem_weilDivisors P0 hg) z, Theta_apply]

end ThetaX0

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Mult2 =====
section

/-!
# Unit S4-ThetaSquare, file Mult2: multiplicity one of `Θ` along the plus-curve (F6b)

* `avoid_Theta`: a map to `J` with one point off `W` avoids `Θ`;
* `kappa`: the plus-curve chart map `κ = Spec (lawMapPlus) : Spec R2 → X0`, `jMap_transl`, `kappa_kpt`;
* `lawMapPlus_normS`: `κ^* (Nm t) = t · ∏_{i ≠ i0} a_i(t)`;
* `fpull_kappa`, `ord_fpull_kappa`: `κ^* (Nm t)` has order one at a `K`-point `x` when `t` is a uniformizer at
  `ptR2 x` with no zero at the other points `a_i`;
* **`cpull_kappa_eq_one`**: `(τ ∘ κ)^* Θ` has multiplicity exactly one at every `K`-point `x` of the plus-curve
  (`τ = τ_{c_φ⁻¹}`, `φ = ptR2 x`): lower bound by `exists_eta` + `cpull_pos`, upper bound by `cpull_le_ord` with the
  norm `Nm t` (`normS_mem_eta`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section Mult2

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- A map to `J` with one point off `W` avoids `Θ`. -/
theorem avoid_Theta {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ (Jac K F).left) {y : C}
    (hy : f y ∉ W P0) : Avoid f (Theta P0) := by
  refine ⟨(W P0)ᶜ, (isClosed_W P0).isOpen_compl,
    fun h => hy ((xi_specializes f y).mem_closed (isClosed_W P0) h), fun w hw => ?_⟩
  rw [Theta_apply, if_neg]
  rintro rfl
  exact hw (by rw [← closure_zTheta P0]; exact subset_closure (Set.mem_singleton _))

variable (c0 : K) (a : Fin (genusFK K F) → (Rfin K F →ₐ[K] K)) (i0 : Fin (genusFK K F))

variable (hg : 0 < genusFK K F) (c : (Rfin K F →ₐ[K] K) → (𝟙_ (Over (Spec (.of K))) ⟶ Jac K F))
  (hc : ∀ φ, ((Multiplicative.toAdd (jacPicEquiv K F (c φ)) : Pic0K K F) : PicK K F) =
    clsK K F (Finsupp.single (Sum.inl (ptP φ)) 1) + n0 K F • clsK K F (Finsupp.single P0 1) - thetaK K F)

set_option maxHeartbeats 1000000 in
include hg hc in
/-- Upper bound: the multiplicity is at most the order of `κ^* (Nm t)`, which is one. -/
theorem cpull_kappa_le_one [IsDomain (R2 c0 a i0)] (x : R2 c0 a i0 →ₐ[K] K)
    (hA' : Avoid (kappa c0 a i0) (JacDivisors.pullback (tauX (c (ptR2 c0 a i0 x))⁻¹) (Theta P0))) :
    cpull (kappa c0 a i0) (JacDivisors.pullback (tauX (c (ptR2 c0 a i0 x))⁻¹) (Theta P0)) (kpt x) ≤ 1 := by
  obtain ⟨t, ht, ht2, htS⟩ := exists_unif (ptR2 c0 a i0 x) ((Finset.univ.erase i0).image a)
    (not_mem_image_plus c0 a i0 x)
  have hcst : ∀ i ∈ Finset.univ.erase i0, a i t ≠ 0 := fun i hi => htS _ (Finset.mem_image_of_mem a hi)
  have hord := ord_kpt_lawMapPlus c0 a i0 x ht ht2 hcst
  have hLN0 : lawMapPlus c0 a i0 (awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) t)) ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, Scheme.ord_zero] at hord
    exact zero_ne_one hord
  have hs0 : (Scheme.ΓSpecIso (.of (LawRing K F))).inv.hom
      (awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) t)) ≠ 0 := fun h =>
    hLN0 (by rw [injective_ΓSpecIso_inv _ (h.trans (map_zero _).symm), map_zero])
  have hg0 : (X0 K F).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of (LawRing K F))).inv.hom
      (awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) t))) ≠ 0 := fun h =>
    hs0 (Scheme.germToFunctionField_injective (X0 K F) ⊤ (h.trans (map_zero _).symm))
  have hle := cpull_le_ord (kappa c0 a i0) (pullback_mem_weilDivisors _ (Theta P0)) hA' hg0
    (avoid_div_kappa c0 a i0 hLN0) (kpt x) (fun z _ hz1 => by
      rw [pullback_tauX_apply P0 hg, div_apply]
      split_ifs with hz
      · have hN := normS_mem_eta P0 hg c hc (ptR2 c0 a i0 x) (fun h0 => ht2 (by rw [h0]; exact Submodule.zero_mem _)) ht
          (x.comp (lawMapPlus c0 a i0)) (mem_ptSet_plus c0 a i0 x) (eq_of_mem_ptSet_plus c0 a i0 x hcst) hz
        have hzr : z ∉ (X0 K F).basicOpen ((Scheme.ΓSpecIso (.of (LawRing K F))).inv.hom
            (awayι (K := K) (lawPre K F).u0 (normS K (g := genusFK K F) t))) := by
          rw [mem_basicOpen_X0, not_not]
          exact hN
        have := ord_germ_pos (show z ∈ (⊤ : (X0 K F).Opens) from trivial) hz1 hs0 hzr
        omega
      · exact ord_germ_nonneg _ trivial)
  rwa [fpull_kappa, hord] at hle

include hg hc in
/-- Lower bound: `κ (kpt x)` lies on the translate of `W`. -/
theorem one_le_cpull_kappa [IsDomain (R2 c0 a i0)] (x : R2 c0 a i0 →ₐ[K] K)
    (hA' : Avoid (kappa c0 a i0) (JacDivisors.pullback (tauX (c (ptR2 c0 a i0 x))⁻¹) (Theta P0))) :
    1 ≤ cpull (kappa c0 a i0) (JacDivisors.pullback (tauX (c (ptR2 c0 a i0 x))⁻¹) (Theta P0)) (kpt x) := by
  have hy : tauX (c (ptR2 c0 a i0 x))⁻¹ (kappa c0 a i0 (kpt x)) ∈ W P0 := by
    rw [kappa_kpt, tauX_apply]
    exact mem_transl_W P0 c hc _ _ (mem_ptSet_plus c0 a i0 x)
  obtain ⟨z₀, hz₀, hsp⟩ := exists_eta P0 _ hy
  have hpos := cpull_pos (kappa c0 a i0) (pullback_mem_weilDivisors _ (Theta P0)) hA'
    (coheight_kpt_R2 c0 a i0 x)
    (fun z _ _ => by rw [pullback_tauX_apply P0 hg]; split_ifs <;> norm_num) hsp
    (by rw [pullback_tauX_apply P0 hg, if_pos hz₀]; norm_num)
  omega

include hg hc in
/-- **Multiplicity one along the plus-curve** (F6b): at every `K`-point `x` of `Spec R2`, the pull-back of `Θ`
along `τ_{c_φ⁻¹} ∘ κ` (`φ = ptR2 x`) has multiplicity exactly one. -/
theorem cpull_kappa_eq_one [IsDomain (R2 c0 a i0)] (x : R2 c0 a i0 →ₐ[K] K)
    (hA : Avoid (kappa c0 a i0 ≫ tauX (c (ptR2 c0 a i0 x))⁻¹) (Theta P0)) :
    cpull (kappa c0 a i0 ≫ tauX (c (ptR2 c0 a i0 x))⁻¹) (Theta P0) (kpt x) = 1 := by
  have hD := theta_mem_weilDivisors P0 hg
  rw [cpull_comp _ _ hD hA]
  have hA' := avoid_pullback _ _ hD hA
  exact le_antisymm (cpull_kappa_le_one P0 c0 a i0 hg c hc x hA') (one_le_cpull_kappa P0 c0 a i0 hg c hc x hA')

end Mult2

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve1 =====
section

/-!
# Unit S4-ThetaSquare, file Curve1: the curve cycle `D_e = f_e^* Θ` on `X1` (T4c, part 1)

* `fe P0 e = AJ ≫ transl e : X1 → J` (`p ↦ AJ(p) · e`), `feX` its underlying scheme map, `comp_fe`, `mem_W_fe`;
* **`Dc P0 e := cpull (feX P0 e) Θ`**, a cycle on the curve `X1`; `Dc_nonneg`, `Dc_eq_zero` (support in `f_e⁻¹ W`);
* `plusX` is an open immersion (`ι2`), and `plusX ≫ f_{cE · d} = τ_d ∘ κ` (`plusX_fe`);
* **`Dc_plusX_eq_one`**: `D_e` has multiplicity exactly one at the point `plusX (kpt x)` when `e = cE · c_φ⁻¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete
open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB RamanujanPetersson.JacDivisors

universe u

section Curve1

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **The curve cycle** `D_e := f_e^* Θ` on `X1`. -/
noncomputable def Dc (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : AlgebraicCycle (X1 K F) ℤ :=
  cpull (feX P0 e) (Theta P0)

theorem theta_eq_zero_of_not_mem {w : (Jac K F).left} (hw : w ∉ W P0) : Theta P0 w = 0 := by
  rw [Theta_apply, if_neg]
  rintro rfl
  exact hw (by rw [← closure_zTheta P0]; exact subset_closure (Set.mem_singleton _))

end Curve1

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve5 =====
section

/-!
# Unit S4-ThetaSquare, file Curve5: the pull-back `D_e` as a divisor, and the curve-level square (T4c (C), T5)

* `IsGoodFor P0 W0 e G`: the hypotheses under which `D_e = AJ^*(Θ translated by e)` is the reduced divisor `G`
  (`G ≥ 0` reduced of degree `g` with `ℓ(G) = 1`, the class of `e` is `[W0 - G] - (g-2)[P0]`, `f_e` avoids `Θ`, and for
  each `v ∈ G` the class `W0 - G + 2[v]` has `ℓ = 1` and contains the divisor of an `X0` point);
* **`Dc_kpt_eq`**: then `D_e (q) = G (kPl q)` at every `K`-point `q` of `X1`; `Dc_generic`: `D_e (η) = 0`;
* `sub_mem_PrincK`: `e1 e2 = e3 e4` forces `G1 + G2 - G3 - G4 ∈ PrincK`;
* **`square_curve`** (the curve-level theorem of the square): for good `e1, e2, e3, e4` with `e1 e2 = e3 e4`, the cycle
  `D_{e1} + D_{e2} - D_{e3} - D_{e4}` on `X1` is the principal divisor `G1 + G2 - G3 - G4` (on `K`-points, and `0` at `η`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Curve5

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **`e` is good for `G`**: the hypotheses under which `D_e` is the reduced divisor `G`. -/
structure IsGoodFor (P0 : Place K F) (W0 : Places.Divisor K F) (e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (G : Places.Divisor K F) : Prop where
  nonneg : 0 ≤ G
  deg : G.deg = genusFK K F
  ell : ellFK K F G = 1
  red : ∀ v, G v ≤ 1
  cls : ((Multiplicative.toAdd (jacPicEquiv K F e) : Pic0K K F) : PicK K F) =
    clsK K F (W0 - G) - ((genusFK K F : ℤ) - 2) • clsK K F (Finsupp.single P0 1)
  avoid : Avoid (feX P0 e) (Theta P0)
  ptX0 : ∀ v, 1 ≤ G v → ellFK K F (W0 - G + Finsupp.single v 2) = 1 ∧
    ∃ yR : LawRing K F →ₐ[K] K, clsK K F (Zdiv (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)))) =
      clsK K F (W0 - G + Finsupp.single v 2)

end Curve5

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve6 =====
section

/-!
# Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)

* `ell_two_eq_one`: for `G ≥ 0` reduced of degree `g` with `ℓ(G) = 1`, `ℓ(W0 - G + 2[v]) = 1` for every place `v`;
* `exists_cK`, `exists_c2`: the constant `K`-points of classes `[W0] - (g-2)[P0] - [Θ]` and `g[P0] - [Θ]`;
* `exists_kJ`: a `K`-point of `J` whose closed point lies in `jX0 (X0)` is `kJ yR`;
* `avoid_of_not_mem`: `e ∉ W` makes `f_e` avoid `Θ`;
* **`isGoodFor_of`**: if `e ∉ W`, `c_K e⁻¹ ∈ jX0 (X0)`, and `AJ(q)² e c_2 ∈ jX0 (X0)` whenever `f_e (q) ∈ W`, then
  `e` is good for some `G` (`IsGoodFor P0 W0 e G`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Curve6

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- `e ∉ W` makes `f_e` avoid `Θ` (`f_e (P0) = e`). -/
theorem avoid_of_not_mem (P0 : Place K F) {e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (ha : e.left (IsLocalRing.closedPoint K) ∉ W P0) : Avoid (feX P0 e) (Theta P0) := by
  obtain ⟨q0, hq0⟩ := exists_kX1 P0 P0
  refine avoid_Theta P0 (feX P0 e) (y := q0.left (IsLocalRing.closedPoint K)) ?_
  rw [feX_kpt, comp_fe, hq0, ajK_self, _root_.one_mul]
  exact ha

end Curve6

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve9 =====
section

/-!
# Unit S4-ThetaSquare, file Curve9: the good open set is nonempty and dense (T4c (D), nonemptiness, part 2)

On `X1^g` (irreducible) the three open conditions on `p`, with `e := e_M(p) = c_3 Φ_g(p)⁻¹`:
* `Ua`: `c_K e⁻¹ ∈ jX0 (X0)`; `Ub`: `e ∉ W`; `Uj j`: `AJ(p_j)² e c_2 ∈ jX0 (X0)` (each nonempty);
* `mem_Ogood_of_U`: a `K`-point `p` in all of them gives `e ∈ Ogood` (`f_e (q) ∈ W` forces `q = p_j` for some `j`);
* **`exists_kpt_Ogood`**, **`nonempty_Ogood`**, **`dense_Ogood`**: `Ogood P0 cK c2` has a `K`-point and is dense in `J`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Curve9

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F) (cK c2 c3 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)

/-- **`Ogood` has a `K`-point** (for any `c_K` and a `c_2` of class `g[P0] - [Θ]`). -/
theorem exists_kpt_Ogood (hg : 0 < genusFK K F) {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0)
    {c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F}
    (hc2 : ((Multiplicative.toAdd (jacPicEquiv K F c2) : Pic0K K F) : PicK K F) =
        (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1) - thetaK K F) :
    ∃ e : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, e.left (IsLocalRing.closedPoint K) ∈ Ogood P0 cK c2 := by
  obtain ⟨c3, hc3⟩ := exists_c3 P0 hW
  have hUo : IsOpen ((Ua P0 cK c3 ∩ Ub P0 c3) ∩ ⋂ j, Uj P0 c2 c3 j) :=
    ((isOpen_Ua P0 cK c3).inter (isOpen_Ub P0 c3)).inter (isOpen_iInter_of_finite fun j => isOpen_Uj P0 c2 c3 j)
  have hU : ((Ua P0 cK c3 ∩ Ub P0 c3) ∩ ⋂ j, Uj P0 c2 c3 j).Nonempty :=
    nonempty_preirreducible_inter ((isOpen_Ua P0 cK c3).inter (isOpen_Ub P0 c3))
      (isOpen_iInter_of_finite fun j => isOpen_Uj P0 c2 c3 j)
      (nonempty_preirreducible_inter (isOpen_Ua P0 cK c3) (isOpen_Ub P0 c3) (nonempty_Ua P0 cK c3)
        (nonempty_Ub P0 c3 hg))
      (nonempty_iInter_of_open _ (fun j => isOpen_Uj P0 c2 c3 j) fun j => nonempty_Uj P0 hg hW hc2 hc3 j)
  haveI : JacobsonSpace (PP K F (genusFK K F)).left :=
    LocallyOfFiniteType.jacobsonSpace (PP K F (genusFK K F)).hom
  obtain ⟨z, hzU, hzc⟩ := nonempty_inter_closedPoints hU hUo.isLocallyClosed
  let p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F (genusFK K F) :=
    Over.homMk (pointOfClosedPoint (PP K F (genusFK K F)).hom z hzc) (pointOfClosedPoint_comp _ _ _)
  have hp : p.left (IsLocalRing.closedPoint K) = z :=
    pointOfClosedPoint_apply (PP K F (genusFK K F)).hom z hzc _
  rw [← hp] at hzU
  obtain ⟨⟨ha, hb⟩, hc⟩ := hzU
  exact ⟨_, mem_Ogood_of_U P0 cK c2 hg hW hc3 p ha hb (Set.mem_iInter.1 hc)⟩

end Curve9

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_Deg =====
section

/-!
# S4-ThetaCube, T8a: the inputs `hD` and `hproj` of DegPoly for the theta divisor

* `polyEnd_one`: `1(π) = 𝟙`.
* `exists_avoid`, `cTh P0 hg φ := (φ ≫ τ_b)^* Θ` for a translate `b` whose image avoids `Θ`.
* `iform_cTh`: `(cTh φ)^g = deg φ · (Θ^g)`.
* `formTh g hdim`: the intersection form as a multilinear map (`DegPoly.formOfAdd` of `iform`).
* `hD_Th`, `hproj_Th`: the hypotheses `hD` and `hproj` of `DegPoly.degreeDataOfQuad` for
  `c G := cTh (polyEnd π G)` and `deg G := degree (polyEnd π G).left`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Poly

end Poly

section Theta

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- Every endomorphism has a translate whose generic image avoids `Θ`. -/
lemma exists_avoid (hg : 0 < genusFK K F) (φ : Jac K F ⟶ Jac K F) [IsMonHom φ] :
    ∃ b : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F, Avoid (φ ≫ transl (Jac K F) b).left (Theta P0) := by
  obtain ⟨x, hx⟩ := exists_not_mem_W P0 hg
  refine ⟨x, avoid_Theta P0 _ (y := pt (Jac K F) 1) ?_⟩
  rw [← pt_comp, ← Category.assoc, MonObj.one_comp, pt_comp, transl_pt, _root_.one_mul]
  exact hx

/-- The pulled-back theta divisor `(φ ≫ τ_b)^* Θ`, for a chosen translate `b` avoiding `Θ`. -/
noncomputable def cTh (hg : 0 < genusFK K F) (φ : Jac K F ⟶ Jac K F) [IsMonHom φ] :
    AlgebraicCycle (Jac K F).left ℤ :=
  cpull (φ ≫ transl (Jac K F) (exists_avoid P0 hg φ).choose).left (Theta P0)

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Cover =====
section

/-!
# S4-ThetaCube, file Cover (D-A, rest): the line test on `X1^n`

* `coheight_kpt_X1`: `K`-points of `X1` have codimension one (singleton chart, `Sym¹` regular of dimension one);
* **`eq_zero_of_lines`**: let `E` be a Weil divisor on `X1^n` (factorial stalks) and, for each direction `i`, `B i`
  a proper closed subset, saturated for the `i`-th lines, such that for every `K`-point `p ∉ B i` the `i`-th line
  through `p` avoids `E` and pulls `E` back to `0` at the parameter of `p`. Then `E = 0`.
  Proof: a point `y` of codimension one off some `B i` is handled by the curve test (`eq_zero_of_tests`) with the
  `i`-th lines through the closed points of `(B i)ᶜ`. If `y ∈ ⋂ B i`, then `Y = closure {y}` is a component of every
  `B i`; off the other components every line through a point of `Y` stays in `Y`, so `Y = X1^n` by `reach`, and `y`
  would be the generic point.
* `eq_zero_of_lines'`: the same with `ℓ^* E = 0` as a cycle.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Cover

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {n : ℕ} [∀ y : (PP K F n).left, UniqueFactorizationMonoid ((PP K F n).left.presheaf.stalk y)]

/-- **The line test on `X1^n`.** -/
theorem eq_zero_of_lines {E : AlgebraicCycle (PP K F n).left ℤ} (hE : E ∈ weilDivisors (PP K F n).left)
    (B : Fin n → Set (PP K F n).left) (hB : ∀ i, IsClosed (B i)) (hBne : ∀ i, B i ≠ Set.univ)
    (hsat : ∀ i (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n), p.left (IsLocalRing.closedPoint K) ∈ B i →
      Set.range (line K F n i p).left ⊆ B i)
    (htest : ∀ i (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n), p.left (IsLocalRing.closedPoint K) ∉ B i →
      Avoid (line K F n i p).left E ∧
        cpull (line K F n i p).left E ((p ≫ prj K F n i).left (IsLocalRing.closedPoint K)) = 0) :
    E = 0 := by
  haveI : JacobsonSpace (PP K F n).left := LocallyOfFiniteType.jacobsonSpace (PP K F n).hom
  haveI : CompactSpace (PP K F n).left := QuasiCompact.compactSpace_of_compactSpace (PP K F n).hom
  haveI : IsNoetherian (PP K F n).left := {}
  have hval : ∀ i (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n),
      (line K F n i p).left ((p ≫ prj K F n i).left (IsLocalRing.closedPoint K)) =
        p.left (IsLocalRing.closedPoint K) := fun i p =>
    congrArg (fun φ => φ.left (IsLocalRing.closedPoint K)) (line_val n i p)
  refine eq_zero_of_tests (C := X1 K F) hE fun y hy => ?_
  by_cases hyB : ∃ i, y ∉ B i
  · obtain ⟨i, hi⟩ := hyB
    refine ⟨(B i)ᶜ, (hB i).isOpen_compl, hi, fun z hz hzc => ?_⟩
    obtain ⟨p, rfl⟩ := exists_kpt_of_closed (K := K) (F := F) n hzc
    obtain ⟨hA, h0⟩ := htest i p hz
    exact ⟨(line K F n i p).left, (p ≫ prj K F n i).left (IsLocalRing.closedPoint K), hval i p,
      coheight_kpt_X1 _, hA, h0⟩
  exfalso
  push Not at hyB
  set Y : Set (PP K F n).left := closure {y} with hYdef
  have hYB : ∀ i, Y ⊆ B i := fun i => closure_minimal (Set.singleton_subset_iff.mpr (hyB i)) (hB i)
  have hR : ∀ i, ∃ R : Set (PP K F n).left, IsClosed R ∧ y ∉ R ∧ B i ⊆ Y ∪ R := by
    intro i
    obtain ⟨T, hT, hST⟩ := NoetherianSpace.exists_finset_irreducible (⟨B i, hB i⟩ : Closeds (PP K F n).left)
    have hCB : ∀ C ∈ T, (C : Set (PP K F n).left) ⊆ B i := fun C hCT x hx => by
      have h : C ≤ T.sup id := Finset.le_sup (f := id) hCT
      rw [← hST] at h
      exact SetLike.coe_subset_coe.mpr h hx
    refine ⟨⋃ C ∈ {C | C ∈ T ∧ (C : Set (PP K F n).left) ≠ Y}, (C : Set (PP K F n).left), ?_, ?_, ?_⟩
    · exact (T.finite_toSet.subset fun C hC => hC.1).isClosed_biUnion fun C _ => C.isClosed
    · rw [Set.mem_iUnion₂]
      rintro ⟨C, ⟨hCT, hCY⟩, hyC⟩
      have hgen := (hT ⟨C, hCT⟩).isGenericPoint_genericPoint C.isClosed
      have ht := IntersectC.eq_of_coheight_one (hB i) (hBne i) hy (hCB C hCT hgen.mem) (hgen.specializes hyC)
      apply hCY
      rw [hYdef, ← ht]
      exact hgen.def.symm
    · intro z hz
      have hzT : z ∈ ((T.sup id : Closeds (PP K F n).left) : Set (PP K F n).left) := by rw [← hST]; exact hz
      rw [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Set.mem_iUnion₂] at hzT
      obtain ⟨C, hCT, hzC⟩ := hzT
      by_cases hCY : (C : Set (PP K F n).left) = Y
      · exact Or.inl (hCY ▸ hzC)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨C, ⟨hCT, hCY⟩, hzC⟩)
  choose R hRc hyR hBR using hR
  have hUo : IsOpen (⋂ i, (R i)ᶜ) := isOpen_iInter_of_finite fun i => (hRc i).isOpen_compl
  have hyU : y ∈ ⋂ i, (R i)ᶜ := Set.mem_iInter.mpr fun i => hyR i
  have hlines : LinesIn K F n Y (⋂ i, (R i)ᶜ) := by
    rintro p ⟨hpY, hpU⟩ i
    have hirr : IsIrreducible (Set.range (line K F n i p).left) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (line K F n i p).left.continuous.continuousOn
    have hsub : Set.range (line K F n i p).left ⊆ Y ∪ R i := (hsat i p (hYB i hpY)).trans (hBR i)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible Y (R i) isClosed_closure
      (hRc i) hsub with h | h
    · exact h
    · exact absurd (h ⟨_, hval i p⟩) (Set.mem_iInter.mp hpU i)
  have hYU := reach (K := K) (F := F) n Y (⋂ i, (R i)ᶜ) isClosed_closure isIrreducible_singleton.closure hUo
    ⟨y, subset_closure rfl, hyU⟩ hlines
  have hmax : IsMax y := fun b _ => specializes_iff_mem_closure.mpr (Set.eq_univ_iff_forall.mp hYU b)
  rw [Order.coheight_eq_zero.mpr hmax] at hy
  exact zero_ne_one hy

end Cover

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_CubeZ =====
section

/-!
# S4-ThetaCube, file CubeZ (T5b): the cube divisor on `J^3` and its pull-back along `(α, β, ga)`

* instances on `J ⊗ J` and `P := J ⊗ (J ⊗ J)`: integral, locally Noetherian, factorial stalks;
* `q1 q2 q3 : P ⟶ J` (projections), `cubeMap α β ga = lift α (lift β ga)`;
* `cubeZ P0 x0`: the seven-term combination of `(m_S ≫ τ_{x0})^* Θ` on `P`;
* **`cpull_cubeZ`**: `(α, β, ga)^* cubeZ = cubeC (φ ↦ (φ ≫ τ_{x0})^* Θ) α β ga` (seven `Avoid` hypotheses);
* `cpull_cubeZ_hom`: the same for homomorphisms, when `x0 ∉ W`;
* **`cubeC_mem_numKer`**: if a positive multiple of `cubeZ P0 x0` is principal on `P`, the cube relation holds
  numerically for `c φ := (φ ≫ τ_{x0})^* Θ` and all homomorphisms `α β ga`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

end General

section Theta

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- `(m ≫ τ_{x0})^* Θ` on `J^3`, for a dominant `m ≫ τ_{x0}`. -/
noncomputable def pbTh (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (m : Jac K F ⊗ (Jac K F ⊗ Jac K F) ⟶ Jac K F)
    [IsDominant (m ≫ transl (Jac K F) x0).left] : AlgebraicCycle (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left ℤ :=
  JacDivisors.pullback (m ≫ transl (Jac K F) x0).left (Theta P0)

lemma pbTh_mem (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (m : Jac K F ⊗ (Jac K F ⊗ Jac K F) ⟶ Jac K F)
    [IsDominant (m ≫ transl (Jac K F) x0).left] :
    pbTh P0 x0 m ∈ weilDivisors (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left :=
  pullback_mem_weilDivisors _ _

/-- A map sending the unit to the unit avoids `Θ` after translating by `x0 ∉ W`. -/
lemma avoid_of_one_comp (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hx0 : pt (Jac K F) x0 ∉ W P0)
    (φ : Jac K F ⟶ Jac K F) (h : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) ≫ φ = 1) :
    Avoid (φ ≫ transl (Jac K F) x0).left (Theta P0) := by
  refine avoid_Theta P0 _ (y := pt (Jac K F) 1) ?_
  rw [← pt_comp, ← Category.assoc, h, pt_comp, transl_pt, _root_.one_mul]
  exact hx0

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Sym =====
section

/-!
# S4-ThetaCube, file Sym (T8b): the symmetric divisor `D' = Θ_{x0} + [-1]^* Θ_{x0}`

* `algebraMap_generic`, **`cpull_eq_pullback`**: for a dominant map, `cpull` is `JacDivisors.pullback`;
* `negJ = (𝟙 J)⁻¹` (the inverse map), `comp_negJ : φ ≫ negJ = φ⁻¹`;
* `DTh P0 x0 := τ_{x0}^* Θ + (negJ ≫ τ_{x0})^* Θ`: Weil (`DTh_mem`), effective (`DTh_nonneg`);
* `avoid_DTh`: every homomorphism avoids `DTh P0 x0` when `x0 ∉ W`;
* **`cpull_DTh`**: `φ^* D' = (φ ≫ τ_{x0})^* Θ + (φ⁻¹ ≫ τ_{x0})^* Θ`;
* **`cpull_inv_DTh`**: `(φ⁻¹)^* D' = φ^* D'` (exact symmetry).
-/

set_option autoImplicit false

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section General

end General

section Theta

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- The symmetric divisor `D' = τ_{x0}^* Θ + (negJ ≫ τ_{x0})^* Θ`. -/
noncomputable def DTh (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : AlgebraicCycle (Jac K F).left ℤ :=
  JacDivisors.pullback (transl (Jac K F) x0).left (Theta P0) +
    JacDivisors.pullback (negJ K F ≫ transl (Jac K F) x0).left (Theta P0)

lemma DTh_mem (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) : DTh P0 x0 ∈ weilDivisors (Jac K F).left :=
  (weilDivisors _).add_mem (pullback_mem_weilDivisors _ _) (pullback_mem_weilDivisors _ _)

lemma avoid_one_transl (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hx0 : pt (Jac K F) x0 ∉ W P0) :
    Avoid (transl (Jac K F) x0).left (Theta P0) := by
  have h := avoid_of_one_comp P0 x0 hx0 (𝟙 _) (Category.comp_id _)
  rw [Category.id_comp] at h
  exact h

lemma avoid_negJ_transl (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (hx0 : pt (Jac K F) x0 ∉ W P0) :
    Avoid (negJ K F ≫ transl (Jac K F) x0).left (Theta P0) :=
  avoid_of_one_comp P0 x0 hx0 _ (by rw [negJ, ← GrpObj.inv_eq_inv]; exact GrpObj.one_inv)

end Theta

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Surj =====
section

/-!
# S4-ThetaCube, file Surj (D-C2): a surjection from `X1^n` detects Weil divisors by lines

Let `Φ : X1^n ⟶ Y` be surjective (`Y` integral, locally Noetherian, factorial stalks) and `E` a Weil divisor on `Y`
such that for every `K`-point `p` of `X1^n` and every direction `i`, the composite `line i p ≫ Φ`, whenever it avoids
`E`, pulls `E` back to `0` at the parameter of `p`. Then `E = 0`.
Proof: if `E y > 0` (`y` of codimension one), `exists_open_test` gives an open `U ∋ y` on which (a) every avoiding
test curve through `closure {y} ∩ U` has positive pull-back and (b) every curve through `U` whose generic point
leaves `closure {y}` avoids `E`. Take a component `T'` of `Φ⁻¹ (closure {y})` maximal among those meeting the fibre
over `y`; its generic point lies over `y`. Off the other components, every line through a point of `T' ∩ Φ⁻¹ U`
stays in `T'` (else (b) and (a) contradict the hypothesis), so `T' = X1^n` by `reach`, and `y` would be generic.
* `exists_open_test` (general curves and schemes);
* **`eq_zero_of_surj`** (line hypothesis), **`eq_zero_of_cpull_surj`** (`Φ` dominant, `cpull Φ E = 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Test

end Test

section Surj

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]
variable {n : ℕ} {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

lemma false_of_surj_pos (Φ : (PP K F n).left ⟶ Y) (hsurj : Function.Surjective Φ)
    {E : AlgebraicCycle Y ℤ} (hE : E ∈ weilDivisors Y)
    (htest : ∀ i (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n), Avoid ((line K F n i p).left ≫ Φ) E →
      cpull ((line K F n i p).left ≫ Φ) E ((p ≫ prj K F n i).left (IsLocalRing.closedPoint K)) = 0)
    {y : Y} (hy : Order.coheight y = 1) (hpos : 0 < E y) : False := by
  haveI : CompactSpace (PP K F n).left := QuasiCompact.compactSpace_of_compactSpace (PP K F n).hom
  haveI : IsNoetherian (PP K F n).left := {}
  obtain ⟨U, hUo, hyU, ha, hb⟩ := exists_open_test (C := (X1O K F).left) hE hy hpos
  have hTc : IsClosed (Φ ⁻¹' closure {y}) := isClosed_closure.preimage Φ.continuous
  obtain ⟨S, hS, hST⟩ := NoetherianSpace.exists_finset_irreducible
    (⟨Φ ⁻¹' closure {y}, hTc⟩ : Closeds (PP K F n).left)
  have hCT : ∀ C ∈ S, (C : Set (PP K F n).left) ⊆ Φ ⁻¹' closure {y} := fun C hCS x hx => by
    have h : C ≤ S.sup id := Finset.le_sup (f := id) hCS
    rw [← hST] at h
    exact SetLike.coe_subset_coe.mpr h hx
  have hTS : ∀ z ∈ Φ ⁻¹' closure {y}, ∃ C ∈ S, z ∈ (C : Set (PP K F n).left) := fun z hz => by
    have hzT : z ∈ ((S.sup id : Closeds (PP K F n).left) : Set (PP K F n).left) := by rw [← hST]; exact hz
    rw [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Set.mem_iUnion₂] at hzT
    obtain ⟨C, hCS, hzC⟩ := hzT
    exact ⟨C, hCS, hzC⟩
  obtain ⟨a, ha'⟩ := hsurj y
  have haT : a ∈ Φ ⁻¹' closure {y} := by
    show Φ a ∈ closure {y}
    rw [ha']
    exact subset_closure rfl
  set M : Set (Closeds (PP K F n).left) := {C | C ∈ S ∧ y ∈ Φ '' (C : Set (PP K F n).left)} with hM
  have hMfin : M.Finite := S.finite_toSet.subset fun C hC => hC.1
  have hMne : M.Nonempty := by
    obtain ⟨C, hCS, haC⟩ := hTS a haT
    exact ⟨C, hCS, a, haC, ha'⟩
  obtain ⟨C0, hC0⟩ := hMfin.exists_maximal hMne
  obtain ⟨t, hgen⟩ : ∃ t, IsGenericPoint t (C0 : Set (PP K F n).left) :=
    ⟨_, (hS ⟨C0, hC0.1.1⟩).isGenericPoint_genericPoint C0.isClosed⟩
  have hΦt : Φ t = y := by
    obtain ⟨c, hcC, hcy⟩ := hC0.1.2
    have h1 : Φ t ⤳ y := by
      rw [← hcy]
      exact (hgen.specializes hcC).map Φ.continuous
    have h2 : y ⤳ Φ t := specializes_iff_mem_closure.mpr (hCT C0 hC0.1.1 hgen.mem)
    exact (h1.antisymm h2).eq
  set R : Set (PP K F n).left :=
    ⋃ C ∈ {C | C ∈ S ∧ ¬ (C : Set (PP K F n).left) ⊆ C0}, (C : Set (PP K F n).left) with hRdef
  have hRc : IsClosed R :=
    (S.finite_toSet.subset fun C hC => hC.1).isClosed_biUnion fun C _ => C.isClosed
  have htR : t ∉ R := by
    rw [hRdef, Set.mem_iUnion₂]
    rintro ⟨C, ⟨hCS, hCC0⟩, htC⟩
    have hsub : (C0 : Set (PP K F n).left) ⊆ C := by
      rw [← hgen.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr htC) C.isClosed
    exact hCC0 (SetLike.coe_subset_coe.mpr (hC0.2 ⟨hCS, t, htC, hΦt⟩ (SetLike.coe_subset_coe.mp hsub)))
  have hTR : Φ ⁻¹' closure {y} ⊆ (C0 : Set (PP K F n).left) ∪ R := by
    intro z hz
    obtain ⟨C, hCS, hzC⟩ := hTS z hz
    by_cases hCC0 : (C : Set (PP K F n).left) ⊆ C0
    · exact Or.inl (hCC0 hzC)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨C, ⟨hCS, hCC0⟩, hzC⟩)
  have hU'o : IsOpen (Φ ⁻¹' U ∩ Rᶜ) := (hUo.preimage Φ.continuous).inter hRc.isOpen_compl
  have hval : ∀ i (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n),
      (line K F n i p).left ((p ≫ prj K F n i).left (IsLocalRing.closedPoint K)) =
        p.left (IsLocalRing.closedPoint K) := fun i p =>
    congrArg (fun φ => φ.left (IsLocalRing.closedPoint K)) (line_val n i p)
  have hlines : LinesIn K F n (C0 : Set (PP K F n).left) (Φ ⁻¹' U ∩ Rᶜ) := by
    rintro p ⟨hpC, hpU, hpR⟩ i
    by_cases hη : Φ ((line K F n i p).left (genericPoint (X1O K F).left)) ∈ closure {y}
    · have hηC : (line K F n i p).left (genericPoint (X1O K F).left) ∈ (C0 : Set (PP K F n).left) := by
        rcases hTR hη with h | h
        · exact h
        · refine absurd ?_ hpR
          rw [← hval i p]
          exact (xi_specializes _ _).mem_closed hRc h
      rintro _ ⟨c, rfl⟩
      exact (xi_specializes _ c).mem_closed C0.isClosed hηC
    · exfalso
      have hx1 := coheight_kpt_X1 (p ≫ prj K F n i)
      have hxU : ((line K F n i p).left ≫ Φ) ((p ≫ prj K F n i).left (IsLocalRing.closedPoint K)) ∈ U := by
        show Φ ((line K F n i p).left _) ∈ U
        rw [hval i p]
        exact hpU
      have hxy : ((line K F n i p).left ≫ Φ) ((p ≫ prj K F n i).left (IsLocalRing.closedPoint K)) ∈
          closure {y} := by
        show Φ ((line K F n i p).left _) ∈ closure {y}
        rw [hval i p]
        exact hCT C0 hC0.1.1 hpC
      have hA := hb ((line K F n i p).left ≫ Φ) _ hxU hη
      have key := ha ((line K F n i p).left ≫ Φ) _ hxU hxy hx1 hA
      rw [htest i p hA] at key
      exact lt_irrefl _ key
  have hC0U := reach (K := K) (F := F) n (C0 : Set (PP K F n).left) (Φ ⁻¹' U ∩ Rᶜ) C0.isClosed
    (hS ⟨C0, hC0.1.1⟩) hU'o ⟨t, hgen.mem, by show Φ t ∈ U ∧ t ∉ R; exact ⟨hΦt ▸ hyU, htR⟩⟩ hlines
  have hYU : closure {y} = (Set.univ : Set Y) := Set.eq_univ_iff_forall.mpr fun b => by
    obtain ⟨a', rfl⟩ := hsurj b
    refine hCT C0 hC0.1.1 ?_
    rw [hC0U]
    exact Set.mem_univ a'
  have hmax : IsMax y := fun b _ => specializes_iff_mem_closure.mpr (Set.eq_univ_iff_forall.mp hYU b)
  rw [Order.coheight_eq_zero.mpr hmax] at hy
  exact zero_ne_one hy

end Surj

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Slice =====
section

/-!
# S4-ThetaCube, file Slice (D-B2, part 2): `det_k` on `X1^n` and its slices along lines
* `line_prj_self`, `line_prj_ne`: a line against the projections;
* `cval q g` (the constant `g(q)` as an element of `F`), **`cval_mem`**: it lies in `K`;
* `exists_stalk_of_ord`: nonnegative place order at `q` ⇒ regular at the point `q`;
* `zPP`, `detPP` (the determinant `det_k`), `sliceRow`;
* **`slice_detPP`**: `PsiX (fpull line (detPP ..)) = det (sliceRow ..)`; **`avoid_detPP`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Slice

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- The slice matrix over `F`: row `j` is `h` if `τ j = i0`, else the constants `h(p_{τ j})`; then `h(m_i)`. -/
noncomputable def sliceRow (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (h : Fin N ⊕ Fin r → F) :
    Fin N ⊕ Fin r → Fin N ⊕ Fin r → F :=
  fun a l => Sum.elim (fun j => if τ j = i0 then h l else cval K F (p ≫ prj K F n (τ j)) (phiX K F (h l)))
    (fun i => cval K F (m i) (phiX K F (h l))) a

/-- Regularity of the entries of `det_k` at the generic point of a line. -/
theorem reg_detPP (hg : 0 < genusFK K F) (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n)
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (h : Fin N ⊕ Fin r → F) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n)
    (hτ : ∀ j, τ j ≠ i0 → ∀ l, 0 ≤ (kPl (p ≫ prj K F n (τ j))).ord (h l))
    (hm : ∀ i l, 0 ≤ (kPl (m i)).ord (h l)) (a l : Fin N ⊕ Fin r) :
    ∃ w : (X1O K F).left.presheaf.stalk (((line K F n i0 p).left ≫ zPP K F n τ m a) (genericPoint _)),
      algebraMap _ (X1O K F).left.functionField w = phiX K F (h l) := by
  rcases a with j | i
  · by_cases hj : τ j = i0
    · rw [line_zPP_self n τ m i0 p j hj]
      exact ⟨phiX K F (h l), algebraMap_generic _⟩
    · rw [line_zPP_ne n τ m i0 p j hj]
      exact exists_stalk_of_ord hg _ _ (hτ j hj l) (toUnit_comp_apply _ _)
  · rw [line_zPP_inr n τ m i0 p i]
    exact exists_stalk_of_ord hg _ _ (hm i l) (toUnit_comp_apply _ _)

end Slice

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Cof =====
section

/-!
# S4-ThetaCube, file Cof (D-B3, part 1): the slice of `det_k` along a line
* `det_mem_range`: a matrix with entries in `K` has its determinant in `K`;
* **`slice_mem_LFK`** (Laplace along the variable row): the slice lies in `L(D)` when every `h l` does;
* `ptRow` (the point of each row, `q` in the variable rows), `comp_line_zPP`;
* **`ord_slice_pos`**: the slice vanishes at `q` when two rows sit at `q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section Cof

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Laplace along the variable row**: the slice is a `K`-combination of the `h l`. -/
theorem slice_mem_LFK (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (h : Fin N ⊕ Fin r → F) (j0 : Fin N)
    (hτ0 : τ j0 = i0) (hj0 : ∀ j, τ j = i0 → j = j0) (D : Places.Divisor K F) (hD : ∀ l, h l ∈ LFK K F D) :
    (Matrix.of (sliceRow K F n τ m i0 p h)).det ∈ LFK K F D := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ (Sum.inl j0)]
  refine Submodule.sum_mem _ fun l _ => ?_
  have e : Matrix.of (sliceRow K F n τ m i0 p h) (Sum.inl j0) l = h l := by
    simp only [Matrix.of_apply, sliceRow, Sum.elim_inl, if_pos hτ0]
  obtain ⟨c, hc⟩ := det_mem_range (K := K)
    ((Matrix.of (sliceRow K F n τ m i0 p h)).updateRow (Sum.inl j0) (Pi.single l 1)) (by
      intro a l'
      rw [Matrix.updateRow_apply]
      split_ifs with ha
      · rw [Pi.single_apply]
        split_ifs
        exacts [⟨1, map_one _⟩, ⟨0, map_zero _⟩]
      · rcases a with j | i
        · have hj : τ j ≠ i0 := fun h' => ha (by rw [hj0 j h'])
          simp only [Matrix.of_apply, sliceRow, Sum.elim_inl, if_neg hj]
          exact cval_mem _ _
        · simp only [Matrix.of_apply, sliceRow, Sum.elim_inr]
          exact cval_mem _ _)
  rw [e, Matrix.adjugate_apply, ← hc, mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ c (hD l)

/-- The rows of `det_k` restricted to the point `q` of the line. -/
lemma comp_line_zPP (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (q : 𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)
    (a : Fin N ⊕ Fin r) :
    ((toUnit (X1O K F) ≫ q).left ≫ (line K F n i0 p).left) ≫ zPP K F n τ m a =
      (toUnit (X1O K F) ≫ ptRow K F n τ m i0 p q a).left := by
  rw [Category.assoc]
  rcases a with j | i
  · by_cases hj : τ j = i0
    · rw [line_zPP_self n τ m i0 p j hj, Category.comp_id]
      simp only [ptRow, Sum.elim_inl, if_pos hj]
    · rw [line_zPP_ne n τ m i0 p j hj, ← Over.comp_left, ← Category.assoc,
        toUnit_unique ((toUnit (X1O K F) ≫ q) ≫ toUnit (X1O K F)) (toUnit (X1O K F))]
      simp only [ptRow, Sum.elim_inl, if_neg hj]
  · rw [line_zPP_inr n τ m i0 p i, ← Over.comp_left, ← Category.assoc,
      toUnit_unique ((toUnit (X1O K F) ≫ q) ≫ toUnit (X1O K F)) (toUnit (X1O K F))]
    rfl

end Cof

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_NZ =====
section

/-!
# S4-ThetaCube, file NZ (D-B4, part 2): the slices are nonzero
* `ellFK_add_div`, `ellFK_of_clsK_eq`: `ℓ` only depends on the divisor class;
* `sliceRow_of_ne`: the constant rows of a slice are the values at `ptC`;
* **`slice_ne_zero`**: the slice with one variable row is nonzero when `ℓ(H - Zsl) ≤ 1`;
* **`slice_ne_zero_const`**: the all-constant slice is nonzero when `ℓ(H - Zall) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacComplete RamanujanPetersson.JacDivisors RamanujanPetersson.ThetaSquare RamanujanPetersson.JacSym
  RamanujanPetersson.IsogDegA RamanujanPetersson.RR
open RamanujanPetersson.Places (Place)
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section NZ

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

lemma sliceRow_of_ne (n : ℕ) {N r : ℕ} (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (i0 : Fin n) (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (h : Fin N ⊕ Fin r → F) {a : Fin N ⊕ Fin r}
    (ha : ∀ j, a = Sum.inl j → τ j ≠ i0) (l : Fin N ⊕ Fin r) :
    sliceRow K F n τ m i0 p h a l = cval K F (ptC K F n τ m p a) (phiX K F (h l)) := by
  rcases a with j | i
  · simp only [sliceRow, ptC, Sum.elim_inl, if_neg (ha j rfl)]
  · rfl

end NZ

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Maps =====
section

/-!
# S4-ThetaCube, file Maps (D-B4, part 3): the map `Φ3 : X1^n ⟶ J^3` and its lines
* `cpull_pbTh_X1`, **`cpull_cubeZ_X1`**: the cube divisor pulled back along any `f : X1 ⟶ J^3`;
* `comp_finprod`: composition distributes over finite products in the hom-group;
* `psiS P0 n β S := Π_{k : β k ∈ S} pr_k ≫ aj` (blocks given by `β : Fin n → Fin 3`), `psiS_mul`;
* `Phi3 P0 n β := (psiS {0}, psiS {1}, psiS {2})`, `Phi3_q1`, `Phi3_q2`, `Phi3_q3`;
* **`line_psiS_transl`**: along the `i0`-th line through `p`, `psiS S ≫ τ_{x0}` is `f_e` (if `β i0 ∈ S`) or the
  constant `e`, for `e = (p ≫ psiE S i0) * x0`;
* `cpull_const_Theta`: a constant map off `W` pulls `Θ` back to `0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Maps

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **`ψ_S` along the `i0`-th line through `p`.** -/
theorem line_comp_psiS (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) :
    line K F n i0 p ≫ psiS P0 n β S =
      (if β i0 ∈ S then ajO P0 else 1) * (toUnit (X1O K F) ≫ p ≫ psiE P0 n β S i0) := by
  have hc : ∀ k ∈ (Finset.univ.filter (fun k => β k ∈ S)).erase i0,
      line K F n i0 p ≫ prj K F n k ≫ ajO P0 = toUnit (X1O K F) ≫ p ≫ prj K F n k ≫ ajO P0 := by
    intro k hk
    rw [← Category.assoc, line_prj_ne n i0 k (Finset.ne_of_mem_erase hk) p]
    simp only [Category.assoc]
  have hE : toUnit (X1O K F) ≫ p ≫ psiE P0 n β S i0 =
      ∏ k ∈ (Finset.univ.filter (fun k => β k ∈ S)).erase i0, line K F n i0 p ≫ prj K F n k ≫ ajO P0 := by
    rw [Finset.prod_congr rfl hc, psiE, comp_finprod, comp_finprod]
  unfold psiS
  rw [comp_finprod, hE]
  by_cases hS : β i0 ∈ S
  · have hmem : i0 ∈ Finset.univ.filter (fun k => β k ∈ S) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
    rw [if_pos hS, ← Finset.mul_prod_erase _ _ hmem,
      ← Category.assoc, line_prj_self, Category.id_comp]
  · have hnm : i0 ∉ Finset.univ.filter (fun k => β k ∈ S) := fun h => hS (Finset.mem_filter.mp h).2
    rw [if_neg hS, _root_.one_mul, Finset.erase_eq_of_notMem hnm]

end Maps

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Test =====
section

/-!
# S4-ThetaCube, file Test (D-B4, part 4): the line test, one block product `S` at a time
At `z = p_{i0}` on the `i0`-th line through `p`:
* `cpull_detPP_kpt`: the determinant side is `ord_{p_{i0}}` of the slice;
* `ord_slice_const`: an all-constant slice has order `0` everywhere;
* `ord_slice_eq`: the order of a one-variable slice is `G (p_{i0})` once `G ∼ H - Zsl`, `ℓ(G) = 1`;
* `cube_side_mem`, `cube_side_not_mem`: the `Θ` side via `line_psiS_transl`, `Dc_kpt_eq`, `cpull_const_Theta`;
* **`test_mem`**, **`test_not_mem`**: the two sides agree at `z` (both avoid);
* `Zsl_eq`, `jacPic_psiE`, `cls_good_eq`, **`cls_test`**: the class bookkeeping `[G_S] = [H - Zsl_S]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Test

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **`[G_S] = [H - Zsl_S]`** for a block enumeration `τ` and `x0` of class `[W0 + Σ m] - (2g + r - 2)[P0]`. -/
theorem cls_test {W0 G H : Places.Divisor K F} (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3)) (i0 : Fin n)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n) (x0 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {N r : ℕ}
    (τ : Fin N → Fin n) (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) (j0 : Fin N) (hτ0 : τ j0 = i0)
    (hτi : Function.Injective τ) (hτS : ∀ k, β k ∈ S ↔ ∃ j, τ j = k)
    (hx0 : ((Multiplicative.toAdd (jacPicEquiv K F x0) : Pic0K K F) : PicK K F) =
      clsK K F (W0 + ∑ i, Finsupp.single (kPl (m i)) 1) -
        (2 * (genusFK K F : ℤ) + r - 2) • clsK K F (Finsupp.single P0 1))
    (hH : clsK K F H = ((genusFK K F : ℤ) + r + ((Finset.univ.filter (fun k => β k ∈ S)).erase i0).card) •
      clsK K F (Finsupp.single P0 1))
    (hgood : IsGoodFor P0 W0 ((p ≫ psiE P0 n β S i0) * x0) G) :
    clsK K F G = clsK K F (H - Zsl K F n τ m p j0) := by
  rw [Zsl_eq n β S τ m p i0 j0 hτ0 hτi hτS]
  exact cls_good_eq P0 n β S i0 p x0 m hx0 hH hgood.cls

end Test

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Good =====
section

/-!
# S4-ThetaCube, file Good (D-B4, part 5): the bad closed sets `B i` of the line test
* `IsSat n i B`: `B` contains the `i`-th line through each of its `K`-points; `isSat_iUnion`, `isSat_empty`;
* `ConstAlong n i φ`: `φ` is constant along the `i`-th lines; `isSat_preimage`, closure under `≫`, `*`, `⁻¹`,
  constants, `psiE`, `epsS := psiE · x0`;
* `ne_univ_of_compl`: finitely many closed sets with nonempty complements do not cover an irreducible space;
* `exists_ne_place`: every place has a different one;
* **`bad P0 n β i x0 cK c2 A`** `= ⋃ badC`: `e_S(p) ∉ Ogood` (all `S`), `p_k = A l` (`k ≠ i`), `p_k = p_k'`
  (`k ≠ k'`, both `≠ i`), in Abel-Jacobi coordinates; **`isClosed_bad`**, **`isSat_bad`**, **`bad_ne_univ`** (when
  `x0 ∈ Ogood`), **`of_not_mem_bad`** (the three conditions at a good `K`-point).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Good

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

theorem constAlong_prj {n : ℕ} {i k : Fin n} (hk : k ≠ i) : ConstAlong n i (prj K F n k) :=
  fun p => line_prj_ne n i k hk p

variable (n : ℕ) (β : Fin n → Fin 3) (i : Fin n) (x0 cK c2 : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) {s : ℕ}
  (A : Fin s → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))

/-- **The bad set for direction `i`.** -/
noncomputable def bad : Set (PP K F n).left := ⋃ c, badC P0 n β i x0 cK c2 A c

lemma badC_mid (k : Fin n) (l : Fin s) : badC P0 n β i x0 cK c2 A (Sum.inr (Sum.inl (k, l))) =
    if k = i then ∅ else (prj K F n k ≫ ajO P0).left ⁻¹' {pt (Jac K F) (A l ≫ ajO P0)} := rfl

lemma badC_pair (k k' : Fin n) : badC P0 n β i x0 cK c2 A (Sum.inr (Sum.inr (k, k'))) =
    if k = i ∨ k' = i ∨ k = k' then ∅ else
      ((prj K F n k ≫ ajO P0) * (prj K F n k' ≫ ajO P0)⁻¹).left ⁻¹' {pt (Jac K F) 1} := rfl

end Good

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Asm1 =====
section

/-!
# S4-ThetaCube, file Asm1 (D-B4, part 6b): the per-`S` line test with its correction, and the cancellation
* `tauS`, `j0S`: the enumeration of the block `{k | β k ∈ S}`;
* `HS`, `YS`, `Vp`, `VS`: the correction divisors; **`cancel_VS`**: their signed cube sum is `0`;
* **`test_S`**: off `bad i0`, both sides avoid and `cpull det_S = cpull Θ_S + VS_S (p_{i0})`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Asm1

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The determinant divisor of the block `S`. -/
noncomputable def dS (n : ℕ) (β : Fin n → Fin 3) {r : ℕ} (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F))
    (hf : ∀ S : Finset (Fin 3), Fin (Finset.univ.filter (fun k => β k ∈ S)).card ⊕ Fin r → F)
    (S : Finset (Fin 3)) : AlgebraicCycle (PP K F n).left ℤ :=
  JacDivisors.div (PP K F n).left (detPP K F n (tauS n β S) m (hf S))

end Asm1

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_TrNe =====
section

/-!
# S4-ThetaCube, file TrNe (D-C1, part 6): the open `ψ_S⁻¹ VJ` is nonempty
* `VJ_nonempty`: `VJ P0 d` is a nonempty open of `J` (`J` irreducible, `W ≠ J`, translated chart);
* `exists_blocks`: a map `a` with `Σ_{k ∈ s} [a k] = Zdiv T` when `#s = #T`;
* **`psiS_VJ_nonempty`**: `ψ_S⁻¹ VJ ≠ ∅` when `#blk = g` and `[d] = [Θ] - g[P0]`;
* **`trPP_blk`**: the block trace identity `ψ_S^* trJ d f = Σ_{k ∈ blk} pr_k^* f`, unconditionally.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section TrNe

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **`ψ_S⁻¹ VJ` is nonempty** (`#blk = g`, `[d] = [Θ] - g[P0]`): Jacobi inversion on the block. -/
theorem psiS_VJ_nonempty (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3) (S : Finset (Fin 3))
    (hS : (blk n β S).card = genusFK K F) (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F)
    (hd : ((Multiplicative.toAdd (jacPicEquiv K F d) : Pic0K K F) : PicK K F) =
      thetaK K F - (genusFK K F : ℤ) • clsK K F (Finsupp.single P0 1)) :
    ((psiS P0 n β S).left ⁻¹' VJ P0 d).Nonempty := by
  have : JacobsonSpace (Jac K F).left := LocallyOfFiniteType.jacobsonSpace (Jac K F).hom
  obtain ⟨x, hxV, hxc⟩ := nonempty_inter_closedPoints (VJ_nonempty P0 hg d) (isOpen_VJ P0 d).isLocallyClosed
  obtain ⟨e, he⟩ := exists_pt_eq (Jac K F) x hxc
  have heV : e.left (IsLocalRing.closedPoint K) ∈ VJ P0 d := by
    rw [← he] at hxV
    exact hxV
  obtain ⟨yR, -, hmul⟩ := exists_yR_of_mem_VJ P0 d e heV
  have hTc := card_lawPt (K := K) (F := F) yR
  obtain ⟨a, ha⟩ := exists_blocks (blk n β S) (ptSet (yR.comp (awayι (K := K) (lawPre K F).u0)))
    (Finset.card_pos.mp (by rw [hTc]; exact hg)) (hS.trans hTc.symm)
  obtain ⟨p, hp⟩ := exists_pt_coord hg P0 n (fun k => Sum.inl (ptP (a k)))
  have hpe : p ≫ psiS P0 n β S = e := by
    apply (jacPicEquiv K F).injective
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rw [cls_psiS, hS]
    simp only [hp]
    rw [ha, ← hmul, map_mul, toAdd_mul, AddSubgroup.coe_add, cls_kJ, hd]
    abel
  refine ⟨p.left (genericPoint _), ?_⟩
  have hgc : (IsLocalRing.closedPoint K : Spec (.of K)) = genericPoint (𝟙_ (Over (Spec (.of K)))).left :=
    Subsingleton.elim _ _
  show (p ≫ psiS P0 n β S).left (genericPoint (𝟙_ (Over (Spec (.of K)))).left) ∈ VJ P0 d
  rw [hpe, ← hgc]
  exact heV

end TrNe

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_GrA =====
section

/-!
# S4-ThetaCube, file GrA (D-C1, part 7): dominant pull-backs for the Gram matrix
* `fpull_eq_ffMap`, `fpull_comp_dom`: along dominant maps `fpull` is the field map `ffMap`;
* `surjective_hom_of_nonempty`, `surjective_fst_left`, `surjective_snd_left`; `surjective_prj`, `isDominant_prj`;
* `qb b` (the three projections `J^3 ⟶ J`), `isDominant_qb`, `Phi3_qb`;
* **`ffMap_Phi3_fpull`**: `Φ3^# (q_b^# G) = ψ_{b}^# G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Dom

end Dom

section GrA

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

theorem Phi3_qb (n : ℕ) (β : Fin n → Fin 3) (b : Fin 3) : Phi3 P0 n β ≫ qb K F b = psiS P0 n β {b} := by
  fin_cases b
  · exact Phi3_q1 P0 n β
  · exact Phi3_q2 P0 n β
  · exact Phi3_q3 P0 n β

/-- **`Φ3^# (q_b^# G) = ψ_{b}^# G`** (`Φ3` dominant). -/
theorem ffMap_Phi3_fpull (n : ℕ) (β : Fin n → Fin 3) [IsDominant (Phi3 P0 n β).left] (b : Fin 3)
    (G : (Jac K F).left.functionField) :
    (ffMap (Phi3 P0 n β).left).hom (fpull (qb K F b).left G) = fpull (psiS P0 n β {b}).left G := by
  have e : (psiS P0 n β {b}).left = (Phi3 P0 n β).left ≫ (qb K F b).left := by
    rw [← Over.comp_left, Phi3_qb]
  rw [e, fpull_comp_dom, fpull_eq_ffMap, fpull_eq_ffMap]

end GrA

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_GrB =====
section

/-!
# S4-ThetaCube, file GrB (D-C1, part 8): the Gram matrix on `J^3`
* `sum_blk_tauS`, `sum_blk_fiber`: block sums;
* `grJ d S m fR`: `Σ_{b ∈ S} q_b^# trJ d (f_l f_l') + Σ_i f_l(m_i) f_l'(m_i)` on `J^3`;
* **`ffMap_det_grJ`**: `Φ3^# det (grJ) = (det_k)^2` (`det M^2 = det (Mᵀ M)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section GrB

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (K F) in
/-- **The Gram matrix on `J^3`**: `Σ_{b ∈ S} q_b^# trJ d (f_l f_l') + Σ_i f_l(m_i) f_l'(m_i)`. -/
noncomputable def grJ (d : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F) (S : Finset (Fin 3)) {r : ℕ}
    (m : Fin r → (𝟙_ (Over (Spec (.of K))) ⟶ X1O K F)) {I : Type*} (fR : I → Places.Rfin K F) :
    Matrix I I (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left.functionField :=
  Matrix.of fun l l' => ∑ b ∈ S, fpull (qb K F b).left (trJ d (fR l * fR l')) +
    ∑ i, fpull (toUnit (Jac K F ⊗ (Jac K F ⊗ Jac K F)) ≫ m i).left (phiX K F (incB K F (fR l))) *
      fpull (toUnit (Jac K F ⊗ (Jac K F ⊗ Jac K F)) ≫ m i).left (phiX K F (incB K F (fR l')))

end GrB

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_ThetaCube_Surj3 =====
section

/-!
# S4-ThetaCube, file Surj3 (D-C1, part 10): `Φ3 : X1^n ⟶ J^3` is surjective and dominant
* `exists_coords`: coordinates on a block with a prescribed sum of places;
* `exists_pt_Phi3`: Jacobi inversion on each block (`#blk {b} = g`): every `K`-point of `J^3` is `p ≫ Φ3`;
* **`surjective_Phi3`**, **`isDominant_Phi3`** (closed image, contains every closed point, `J^3` Jacobson).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

namespace RamanujanPetersson.ThetaCube

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Order Polynomial
  RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectB
  RamanujanPetersson.ThetaSquare
open RamanujanPetersson.Places (Place)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR RamanujanPetersson.JacComplete

universe u

section Surj3

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (P0 : Place K F)

/-- **Jacobi inversion on `J^3`**: every `K`-point of `J^3` is `p ≫ Φ3` (`#blk {b} = g`). -/
theorem exists_pt_Phi3 (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3)
    (hβ : ∀ b : Fin 3, (blk n β {b}).card = genusFK K F)
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F ⊗ (Jac K F ⊗ Jac K F)) :
    ∃ p : 𝟙_ (Over (Spec (.of K))) ⟶ PP K F n, p ≫ Phi3 P0 n β = a := by
  choose t ht using fun b : Fin 3 =>
    exists_eff_rep P0 (Multiplicative.toAdd (jacPicEquiv K F (a ≫ qb K F b))).2
  choose c hc using fun b : Fin 3 => exists_coords (blk n β {b}) (hβ b) (t b) P0
  obtain ⟨p, hp⟩ := exists_pt_coord hg P0 n (fun k => c (β k) k)
  have key : ∀ b, (p ≫ Phi3 P0 n β) ≫ qb K F b = a ≫ qb K F b := by
    intro b
    rw [Category.assoc, Phi3_qb]
    apply (jacPicEquiv K F).injective
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    have hs : ∑ k ∈ blk n β {b}, Finsupp.single (kPl (p ≫ prj K F n k)) (1 : ℤ) =
        ∑ i, Finsupp.single (t b i) (1 : ℤ) := by
      rw [← hc b]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : β k = b := by simpa [blk] using hk
      simp only [hp k, hk']
    rw [cls_psiS, hβ b, ht b, hs, clsK_sum]
  refine ⟨p, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa [qb, q1] using key 0
  · apply CartesianMonoidalCategory.hom_ext
    · simpa [qb, q2] using key 1
    · simpa [qb, q3] using key 2

/-- **`Φ3` is surjective** (`#blk {b} = g`). -/
theorem surjective_Phi3 (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3)
    (hβ : ∀ b : Fin 3, (blk n β {b}).card = genusFK K F) : Function.Surjective (Phi3 P0 n β).left := by
  have : JacobsonSpace (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left :=
    LocallyOfFiniteType.jacobsonSpace (Jac K F ⊗ (Jac K F ⊗ Jac K F)).hom
  have : IsSeparated (Jac K F ⊗ Jac K F).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : IsSeparated (Jac K F ⊗ (Jac K F ⊗ Jac K F)).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : UniversallyClosed ((Phi3 P0 n β).left ≫ (Jac K F ⊗ (Jac K F ⊗ Jac K F)).hom) := by
    rw [Over.w (Phi3 P0 n β)]; infer_instance
  have := UniversallyClosed.of_comp_of_isSeparated (Phi3 P0 n β).left (Jac K F ⊗ (Jac K F ⊗ Jac K F)).hom
  have hcl : closedPoints (Jac K F ⊗ (Jac K F ⊗ Jac K F)).left ⊆ Set.range (Phi3 P0 n β).left := by
    intro j hj
    let a : 𝟙_ (Over (Spec (.of K))) ⟶ Jac K F ⊗ (Jac K F ⊗ Jac K F) :=
      Over.homMk (pointOfClosedPoint (Jac K F ⊗ (Jac K F ⊗ Jac K F)).hom j hj) (pointOfClosedPoint_comp _ _ _)
    obtain ⟨p, hp⟩ := exists_pt_Phi3 P0 hg n β hβ a
    refine ⟨p.left (IsLocalRing.closedPoint K), ?_⟩
    have h2 : (p ≫ Phi3 P0 n β).left (IsLocalRing.closedPoint K) = j := by
      rw [hp]
      exact pointOfClosedPoint_apply (Jac K F ⊗ (Jac K F ⊗ Jac K F)).hom j hj _
    exact h2
  have h := closure_minimal hcl (Phi3 P0 n β).left.isClosedMap.isClosed_range
  rw [closure_closedPoints] at h
  exact fun j => h (Set.mem_univ j)

/-- **`Φ3` is dominant** (`#blk {b} = g`). -/
theorem isDominant_Phi3 (hg : 0 < genusFK K F) (n : ℕ) (β : Fin n → Fin 3)
    (hβ : ∀ b : Fin 3, (blk n β {b}).card = genusFK K F) : IsDominant (Phi3 P0 n β).left := by
  have : Surjective (Phi3 P0 n β).left := ⟨surjective_Phi3 P0 hg n β hβ⟩
  infer_instance

end Surj3

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_Mor =====
section

/-!
# S4-JacFrob, part Mor: the morphism `J ⟶ J` induced by an endomorphism of `S_g`

Generic (JacComplete context `K F : Type u`, `[IsAlgClosed K]`): a `K`-algebra map `φ : S_g → S_g` with
`φ u0 ≠ 0` gives `rho φ : S_g[1/u0] → S_g[1/u0][1/φ u0]`, hence the partial map `jX0(D(φ u0)) ⇢ J`
(`Spec (rho φ)` followed by `jX0`), and Weil extension (`extJ`) turns it into `mor φ hφ : J ⟶ J` over `K`:
`eJ φ : Spec S_g[1/u0][1/φ u0] ⟶ J`; `eJ_mor`, `eq_mor` are in `Def_RP_JacFrob_MorE`.
The special case `piJ0 hk := mor (PhiS hk g)` is in `Def_RP_JacFrob_PiJ0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Mor

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

/-- **The morphism `J ⟶ J` over `K` induced by `φ`** (Weil extension of `pmap`). -/
noncomputable def mor (hφ : φ (lawPre K F).u0 ≠ 0) : Jac K F ⟶ Jac K F :=
  extJ (pmap φ hφ) (pmap_over φ hφ)

end Mor

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_MorE =====
section

/-!
# S4-JacFrob, part MorE: `mor φ hφ` on `D(φ u0)` and its uniqueness

* `eJ_mor : eJ φ ≫ (mor φ hφ).left = Spec.map (rho φ) ≫ jX0`;
* `eq_mor`: `mor φ hφ` is the only map `J ⟶ J` over `K` with this property.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section Mor

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (φ : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] SymRing K (Places.Rfin K F) (genusFK K F))

theorem eJ_mor (hφ : φ (lawPre K F).u0 ≠ 0) :
    eJ φ ≫ (mor φ hφ).left = Spec.map (CommRingCat.ofHom (rho φ).toRingHom) ≫ jX0 K F := by
  have h : (eJ φ).opensRange.ι ≫ (mor φ hφ).left =
      (eJ φ).isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (rho φ).toRingHom) ≫ jX0 K F :=
    ι_extJ (pmap φ hφ) (pmap_over φ hφ)
  rw [← (eJ φ).isoOpensRange_hom_ι, Category.assoc, h, Iso.hom_inv_id_assoc]

end Mor

end RamanujanPetersson.JacFrob


end


