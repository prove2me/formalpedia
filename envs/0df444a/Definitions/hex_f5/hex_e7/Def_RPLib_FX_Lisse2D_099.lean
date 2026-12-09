-- Prove2me | Definitions.hex_f5.hex_e7.Def_RPLib_FX_Lisse2D_099
-- name    : RPLib_FX_Lisse2D_099
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:12:39.891204+00:00
-- url     : https://prove2.me/theorems/f5e7f69c-4870-576e-bc68-afeb8095f901
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 099
-- statement:
--   File 099 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
--   * `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
--   * `S4.Def_RP_ThetaSquare_Curve2`: Unit S4-ThetaSquare, file Curve2: the support of `D_e` on `K`-points (T4c, part 2; Riemann-Roch only)
--   * `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
--   * `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
--   * `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
--   * `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--   * `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
--   * `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
--   * `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
--   * `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
--   * `S4.Def_RP_Lefschetz_CoverLef`: S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`
--   * `S4.Def_RP_EtPD2_A_H0c`: S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_46.hex_97.Def_RPLib_FX_Lisse2D_092
import Definitions.hex_2c.hex_99.Def_RPLib_FX_Lisse2D_093
import Definitions.hex_ff.hex_02.Def_RPLib_FX_Lisse2D_094
import Definitions.hex_42.hex_fa.Def_RPLib_FX_Lisse2D_095

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 099

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_JacRRFam_I`: Riemann-Roch over an arbitrary field, part I: the classical statements for function fields
* `S4.Def_RP_ThetaSquare_Stab`: Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)
* `S4.Def_RP_ThetaSquare_Curve2`: Unit S4-ThetaSquare, file Curve2: the support of `D_e` on `K`-points (T4c, part 2; Riemann-Roch only)
* `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
* `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
* `S4.Def_RP_ThetaSquare_Curve8`: Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)
* `S4.Def_RP_Lefschetz_ChartE`: S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
* `S4.Def_RP_Lefschetz_BlockE`: S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart
* `S4.Def_RP_Lefschetz_PtE`: S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count
* `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
* `S4.Def_RP_Lefschetz_CurveTr2`: S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`
* `S4.Def_RP_Lefschetz_CoverLef`: S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`
* `S4.Def_RP_EtPD2_A_H0c`: S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_JacRRFam_I =====
section

/-!
# Riemann-Roch over an arbitrary field, part I: the classical statements for function fields

For a function field `F / K(x)` over an ARBITRARY field `K` (e.g. `K = k(V)`, non-perfect and infinite):
`L(D)`, `ℓ(D) = dim_K L(D)`, the genus, canonical divisors; Riemann-Roch
`ℓ(D) - ℓ(W - D) = deg D + ℓ(0) - g`; and when the full constant field is `K` (`constField K F = ⊥`,
e.g. a geometrically integral curve over `K`): `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.RR

section ConcreteK

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-! #### Full constant field `K` (`ℓ(0) = 1`), e.g. a geometrically integral curve over `K` -/

section FullConstantFieldK

variable (hk : Places.constField K F = ⊥)
include hk

/-- **Riemann-Roch** over `K`: `ℓ(D) - ℓ(W - D) = deg D + 1 - g`. -/
theorem riemannRochFK' {W : Places.Divisor K F} (hW : IsCanonicalFK K F W)
    (D : Places.Divisor K F) :
    (ellFK K F D : ℤ) - ellFK K F (W - D) = D.deg + 1 - genusFK K F := by
  have := riemannRochFK hW D
  rw [ellFK_zero_of_bot hk] at this
  exact_mod_cast this

end FullConstantFieldK

end ConcreteK

/-! ### The pole-divisor family and constant field extensions (port of S3 `RR_D` to any `K`) -/

section PoleFamilyK

end PoleFamilyK

section ConstantFieldExtensionK

end ConstantFieldExtensionK

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_ThetaSquare_Stab =====
section

/-!
# Unit S4-ThetaSquare, file Stab: the stabiliser of `W_{g-1}` is trivial (divisor form, Riemann-Roch only)

* `ell_add_single_le`: `ℓ(D + P) ≤ ℓ(D) + 1`;
* `card_le_ell`, `exists_ell_zero`, `exists_ell_one`: for `deg B = 0` and `ℓ(B) = 0` there is a `g`-set `C` of
  distinct points with `ℓ(B + Zdiv C) = 1` (greedy choice, as in `JacLaw_GenNS`, twisted by `B`);
* `exists_eq_of_ell_one`: if `ℓ(D) = 1`, the class of `D` contains exactly one effective divisor;
* **`mem_PrincK_of_stab`**: if `deg B = 0` and `Zdiv S + B` is equivalent to an effective divisor for every
  `(g-1)`-set `S`, then `B` is principal (each point `P` of `C` lies on the unique effective `D'' ~ B + Zdiv C`,
  so `D'' = Zdiv C`).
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

section Stab

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- `ℓ(D + P) ≤ ℓ(D) + 1` (Riemann-Roch). -/
theorem ell_add_single_le (D : Places.Divisor K F) (v : Place K F) :
    ellFK K F (D + Finsupp.single v 1) ≤ ellFK K F D + 1 := by
  obtain ⟨W0, hW⟩ := exists_isCanonicalFK (K := K) (F := F)
  have hk := constField_eq_bot' (K := K) (F := F)
  have h1 := riemannRochFK' hk hW (D + Finsupp.single v 1)
  have h2 := riemannRochFK' hk hW D
  have h3 : ellFK K F (W0 - (D + Finsupp.single v 1)) ≤ ellFK K F (W0 - D) :=
    ellFK_mono (sub_le_sub_left (le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)) _)
  rw [PlacesK.Divisor.deg_add, deg_single_one] at h1
  omega

end Stab

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve2 =====
section

/-!
# Unit S4-ThetaSquare, file Curve2: the support of `D_e` on `K`-points (T4c, part 2; Riemann-Roch only)

Let `G ≥ 0` have degree `g` and `ℓ(G) = 1`, let `W0` be canonical, and let the class of `e ∈ J(K)` be
`[W0 - G] - (g - 2)[P0]`. Then (Milne III.6.7, support part):

* `one_le_ell_iff`: `ℓ(D) ≥ 1` iff the class of `D` contains an effective divisor;
* **`eff_iff_mem_supp`**: `W0 - G + [v]` is equivalent to an effective divisor iff `v ∈ supp G`
  (Riemann-Roch in degree `g - 1` and uniqueness of the effective divisor in the class of `G`);
* `ell_eq_one_of_mem`: for `v ∈ supp G` that effective divisor `E_v` is unique;
* `exists_sum_ajCls_iff`: the Riemann condition of `mem_W_fe` in divisor form;
* **`mem_W_fe_iff`**: `f_e(q) ∈ W` iff `q ∈ supp G`, for every `K`-point `q` of `X1`.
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

section Curve2

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Riemann-Roch support lemma**: for `G ≥ 0` of degree `g` with `ℓ(G) = 1` and a canonical `W0`,
`W0 - G + [v]` is equivalent to an effective divisor iff `v ∈ supp G`. -/
theorem eff_iff_mem_supp {W0 G : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (hG : 0 ≤ G)
    (hd : G.deg = genusFK K F) (h1 : ellFK K F G = 1) (v : Place K F) :
    (∃ E : Places.Divisor K F, 0 ≤ E ∧ clsK K F E = clsK K F (W0 - G + Finsupp.single v 1)) ↔
      1 ≤ G v := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have hrr := riemannRochFK' hk hW (G - Finsupp.single v 1)
  rw [show W0 - (G - Finsupp.single v 1) = W0 - G + Finsupp.single v 1 by abel,
    PlacesK.Divisor.deg_sub, hd, deg_single_one] at hrr
  rw [← one_le_ell_iff (W0 - G + Finsupp.single v 1)]
  constructor
  · intro h
    have h2 : 1 ≤ ellFK K F (G - Finsupp.single v 1) := by omega
    obtain ⟨H, hH, hc⟩ := (one_le_ell_iff _).1 h2
    obtain ⟨f0, -, -, huniq⟩ := exists_eq_of_ell_one h1
    have hc' : clsK K F (H + Finsupp.single v 1) = clsK K F G := by
      rw [clsK_add (K := K) (F := F), hc, ← clsK_add (K := K) (F := F), sub_add_cancel]
    have hHG : H + Finsupp.single v 1 = G :=
      (huniq _ (add_nonneg hH (Finsupp.single_nonneg.2 zero_le_one)) hc').trans (huniq G hG rfl).symm
    rw [← hHG, Finsupp.add_apply, Finsupp.single_eq_same]
    have := Finsupp.le_def.1 hH v
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  · intro hv
    have hGv : 0 ≤ G - Finsupp.single v 1 := by
      rw [Finsupp.le_def]
      intro w
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h
        simpa using hv
      · simpa using Finsupp.le_def.1 hG w
    have h2 := (one_le_ell_iff (G - Finsupp.single v 1)).2 ⟨_, hGv, rfl⟩
    omega

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Geom

end Curve2

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve4 =====
section

/-!
# Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))

* `exists_of_Zdiv_pos`: a place in the support of `Zdiv S` is a point of `S`;
* `exists_mem_X0`: if `ℓ(W0 - G + 2[v]) = 1` and that class contains the reduced divisor `Zdiv S`, then `v ∈ S`;
* `exists_R2pt`: a point `φ` of an `X0` point with `φ(x - c0) ≠ 0` is `ptR2 x` for a `K`-point `x` of a plus chart;
* `Zdiv_image_eq`, `eq_cE`: class bookkeeping (`e = cE · c_φ⁻¹`);
* **`Dc_eq_one`**: for `e` of class `[W0 - G] - (g-2)[P0]` and `q` with `1 ≤ G (kPl q)`, `D_e` is `1` at `q`
  (hypotheses: `ℓ(W0 - G + 2[kPl q]) = 1`, an `X0` point in that class, `f_e` avoids `Θ`).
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

section Curve4

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical

/-- If `ℓ(W0 - G + 2[v]) = 1` (`v ∈ G`) and that class contains `Zdiv S`, then `v` is a point of `S`. -/
theorem exists_mem_X0 {W0 G : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (hG : 0 ≤ G)
    (hd : G.deg = genusFK K F) (h1 : ellFK K F G = 1) {v : Place K F} (hv : 1 ≤ G v)
    (h2 : ellFK K F (W0 - G + Finsupp.single v 2) = 1) (S : Finset (Rfin K F →ₐ[K] K))
    (hy : clsK K F (Zdiv S) = clsK K F (W0 - G + Finsupp.single v 2)) :
    ∃ φ ∈ S, v = Sum.inl (ptP φ) := by
  obtain ⟨E, hE0, hEc⟩ := (eff_iff_mem_supp hW hG hd h1 v).2 hv
  obtain ⟨f0, -, -, huniq⟩ := exists_eq_of_ell_one h2
  have e2 : W0 - G + Finsupp.single v 1 + Finsupp.single v 1 = W0 - G + Finsupp.single v 2 := by
    rw [add_assoc, ← Finsupp.single_add]
    norm_num
  have hE1 : 0 ≤ E + Finsupp.single v 1 := add_nonneg hE0 (Finsupp.single_nonneg.2 zero_le_one)
  have hc1 : clsK K F (E + Finsupp.single v 1) = clsK K F (W0 - G + Finsupp.single v 2) := by
    rw [clsK_add, hEc, ← clsK_add, e2]
  have hZ := (huniq _ (Zdiv_nonneg S) hy).trans (huniq _ hE1 hc1).symm
  have hEv := Finsupp.le_def.1 hE0 v
  have hpos : 1 ≤ Zdiv S v := by
    rw [hZ, Finsupp.add_apply, Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hEv
    omega
  exact exists_of_Zdiv_pos hpos

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

end Geom

end Curve4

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

/-- For `G ≥ 0` reduced of degree `g` with `ℓ(G) = 1`: `ℓ(W0 - G + 2[v]) = 1` for every `v`. -/
theorem ell_two_eq_one {W0 G : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (hG : 0 ≤ G)
    (hd : G.deg = genusFK K F) (h1 : ellFK K F G = 1) (hred : ∀ v, G v ≤ 1) (v : Place K F) :
    ellFK K F (W0 - G + Finsupp.single v 2) = 1 := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have hrr := riemannRochFK' hk hW (W0 - G + Finsupp.single v 2)
  rw [show W0 - (W0 - G + Finsupp.single v 2) = G - Finsupp.single v 2 by abel,
    PlacesK.Divisor.deg_add, PlacesK.Divisor.deg_sub, hd, degFK_canonical hk hW, deg_single'] at hrr
  have h0 : ellFK K F (G - Finsupp.single v 2) = 0 := by
    by_contra hne
    obtain ⟨E, hE, hc⟩ := (one_le_ell_iff (G - Finsupp.single v 2)).1 (by omega)
    obtain ⟨f0, -, -, huniq⟩ := exists_eq_of_ell_one h1
    have hc' : clsK K F (E + Finsupp.single v 2) = clsK K F G := by
      rw [clsK_add (K := K) (F := F), hc, ← clsK_add (K := K) (F := F), sub_add_cancel]
    have hEG : E + Finsupp.single v 2 = G :=
      (huniq _ (add_nonneg hE (Finsupp.single_nonneg.2 zero_le_two)) hc').trans (huniq G hG rfl).symm
    have h2 := hred v
    rw [← hEG, Finsupp.add_apply, Finsupp.single_eq_same] at h2
    have := Finsupp.le_def.1 hE v
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  omega

end Curve6

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve8 =====
section

/-!
# Unit S4-ThetaSquare, file Curve8: points of `X1^g` (T4c (D), nonemptiness, part 1)

* `exists_pt_coord`: a `K`-point of `X1^n` with prescribed coordinates;
* `coe_sum_ajCls`, `deg_sum_single`: classes and degrees of `Σ [t_i]`;
* `exists_c3`: the constant `c_3` of class `[W0] - (g-2)[P0] - g[P0]`;
* `eM c3 : X1^g ⟶ J`, `p ↦ c_3 Φ_g(p)⁻¹`, of class `[W0 - Σ [p_i]] - (g-2)[P0]` (`cls_eM`), surjective on
  `K`-points (`eM_surj`);
* `ell_eq_one_of_not_mem`: `ℓ(G) = 1` when the class `[W0 - G] - (g-2)[P0]` is off `W`;
* `exists_t_swap`: the Riemann-Roch step for the chart condition at a coordinate.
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

section Curve8

open Classical
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- **Chart condition at a coordinate** (Riemann-Roch): for `D0 = Σ [s_i]` (`g` places) and a coordinate `j`,
some `t` with `t j = s j` has `W0 - Σ [t_i] + 2[s_j] ~ D0`. -/
theorem exists_t_swap {W0 : Places.Divisor K F} (hW : IsCanonicalFK K F W0) (s : Fin (genusFK K F) → Place K F)
    (j : Fin (genusFK K F)) :
    ∃ t : Fin (genusFK K F) → Place K F, t j = s j ∧
      clsK K F (W0 - ∑ i, Finsupp.single (t i) 1 + Finsupp.single (s j) 2) =
        clsK K F (∑ i, Finsupp.single (s i) 1) := by
  have hk := constField_eq_bot' (K := K) (F := F)
  have hsplit : ∑ i, Finsupp.single (s i) (1 : ℤ) =
      Finsupp.single (s j) 1 + ∑ i ∈ Finset.univ.erase j, Finsupp.single (s i) 1 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hR : 0 ≤ ∑ i ∈ Finset.univ.erase j, (Finsupp.single (s i) (1 : ℤ) : Places.Divisor K F) :=
    Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 zero_le_one
  obtain ⟨X, hX⟩ : ∃ X : Places.Divisor K F, X = W0 + Finsupp.single (s j) 1 - ∑ i, Finsupp.single (s i) 1 :=
    ⟨_, rfl⟩
  have hrr := riemannRochFK' hk hW X
  have hWX : W0 - X = ∑ i ∈ Finset.univ.erase j, Finsupp.single (s i) 1 := by
    rw [hX, hsplit]
    abel
  have hXd : X.deg = (genusFK K F : ℤ) - 1 := by
    rw [hX, PlacesK.Divisor.deg_sub, PlacesK.Divisor.deg_add, deg_single_one, degFK_canonical hk hW,
      deg_sum_single]
    omega
  have h1 : 1 ≤ ellFK K F (W0 - X) := (one_le_ell_iff _).2 ⟨_, hR, by rw [hWX]⟩
  rw [hXd] at hrr
  obtain ⟨E', hE', hcE'⟩ := (one_le_ell_iff X).1 (by omega)
  have hE'd : E'.deg = (genusFK K F : ℤ) - 1 := by
    have h := congrArg (degPicK K F) hcE'
    simp only [degPicK_clsK] at h
    rw [h, hXd]
  have hE : 0 ≤ E' + Finsupp.single (s j) 1 := add_nonneg hE' (Finsupp.single_nonneg.2 zero_le_one)
  obtain ⟨t', ht'⟩ := exists_sum_single_of_nonneg (genusFK K F) hE
    (by rw [PlacesK.Divisor.deg_add, hE'd, deg_single_one]; ring)
  obtain ⟨j', hj'⟩ : ∃ j', t' j' = s j := by
    by_contra hne
    simp only [not_exists] at hne
    have h0 : (E' + Finsupp.single (s j) 1 : Places.Divisor K F) (s j) = 0 := by
      rw [ht', Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [Finsupp.single_apply, if_neg (hne i)]
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h0
    have := Finsupp.le_def.1 hE' (s j)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  refine ⟨fun i => t' (Equiv.swap j j' i), by simp only [Equiv.swap_apply_left, hj'], ?_⟩
  have hsum : ∑ i, Finsupp.single (t' (Equiv.swap j j' i)) (1 : ℤ) = E' + Finsupp.single (s j) 1 := by
    rw [Equiv.sum_comp (Equiv.swap j j') (fun i => Finsupp.single (t' i) (1 : ℤ)), ← ht']
  have h2 : (Finsupp.single (s j) (2 : ℤ) : Places.Divisor K F) =
      Finsupp.single (s j) 1 + Finsupp.single (s j) 1 := by
    rw [← Finsupp.single_add]
    norm_num
  rw [hsum, h2, show W0 - (E' + Finsupp.single (s j) 1) + (Finsupp.single (s j) 1 + Finsupp.single (s j) 1) =
    W0 + Finsupp.single (s j) 1 - E' by abel, clsK_sub, hcE', ← clsK_sub, hX]
  congr 1
  abel

end Curve8

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_Lefschetz_ChartE =====
section

/-!
# S4-Lefschetz L4g part 1: `K_U` of a finite subcover and the group map to `π₁(U)`

`K` is a function field over `𝔽_q` (S3-Places coordinates), `E ⊆ K_U` a finite subextension inside `K̄`,
`k' = Kc 𝔽_q E` its full constant field. CP4 for `E` lives on `K_U(E) = maxUnram (R_fin(k', E)) E` (inside `Ē`)
and `π₁(E) = Pi1 (R_fin(k', E)) E`; the base lives on `maxUnram (R_fin(𝔽_q, K)) K` (inside `K̄`).
* `uE : K_U(E) ≃+* K_U` with values `ι_E` (`uE_val`);
* `thetaE : π₁(E) →* π₁(U)` (= `pi1Congr ∘ theta ∘ pi1Kc`; equivariance `uE (σ y) = thetaE σ (uE y)` is part 2);
* the tower `O_∞ → R_∞(K) → K_U` and `IsIntegral R_∞(K) x ↔ IsIntegral O_∞ (x : K̄)` (`isIntegral_chartK_iff`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ChartE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

theorem thetaE_apply (σ : Pi1 (Rfin (Kc Fq E) E) E) :
    thetaE Fq K E hE σ =
      pi1CongrEquiv (maxUnram_rfin Fq K).symm (theta Fq[X] K E hE (pi1CongrEquiv (maxUnram_rfin_Kc Fq E) σ)) :=
  rfl

/-! ### The chart of `K` over `∞` in terms of `O_∞(𝔽_q)` -/

end ChartE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ChartE2 =====
section

/-!
# S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover

`E ⊆ K_U` a finite subextension of `K̄`, `k' = Kc 𝔽_q E`. Value lemmas for `jE`, `theta`, `pi1CongrEquiv`
(proved generically, never through `equivOfEq` composites), then:
* `thetaE_val`, `uE_smul`: `uE (σ y) = thetaE σ (uE y)`;
* `isIntegral_chartE_iff`: `IsIntegral R_∞(k', E) y ↔ IsIntegral O_∞(𝔽_q) (y : Ē)`; `isIntegral_iotaE_iff`;
* `chartE : proChart(E) ≃+* proChart(K)` (charts over `∞`), `chartE_smul`, `chartE_symm_smul`;
* boundary primes and inertia correspond: `chartQ`/`chartP`, `isBdryPrime_chartQ/P`, `mem_inertia_chartQ_iff`
  (generic forms `isBdryPrime_comap`, `mem_inertia_comap_iff` for any isomorphism of pro-charts).
Concrete `Ideal.inertia` statements on these charts need `(α := proChart ..)` explicitly (else `α` stays a
metavariable: the chart's `Subalgebra.toSemiring` does not unify with `Ring.toSemiring ?_`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh

noncomputable section

section ValGen

end ValGen

section EqVal

end EqVal

section CongrVal

end CongrVal

section ChartGen

end ChartGen

section ChartE2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

/-- Step 1 of `thetaE_val`: the outer `pi1CongrEquiv`. -/
theorem thetaE_val_o (σ : Pi1 (Rfin (Kc Fq E) E) E) (x : maxUnram (Rfin Fq K) K) :
    ((thetaE Fq K E hE σ x : maxUnram (Rfin Fq K) K) : AlgebraicClosure K) =
      ((theta Fq[X] K E hE (pi1CongrEquiv (maxUnram_rfin_Kc Fq E) σ)
        ((IntermediateField.equivOfEq (maxUnram_rfin Fq K).symm).symm x) : maxUnram Fq[X] K) :
          AlgebraicClosure K) := by
  rw [thetaE_apply]
  exact pi1CongrEquiv_val (maxUnram_rfin Fq K).symm _ x

/-- The value of `thetaE σ` on `K_U`: transport of `σ` along `uE`. -/
theorem thetaE_val (σ : Pi1 (Rfin (Kc Fq E) E) E) (x : maxUnram (Rfin Fq K) K) :
    ((thetaE Fq K E hE σ x : maxUnram (Rfin Fq K) K) : AlgebraicClosure K) =
      ιE K E ((σ ((uE Fq K E hE).symm x) : maxUnram (Rfin (Kc Fq E) E) E) : AlgebraicClosure E) :=
  (thetaE_val_o Fq K E hE σ x).trans ((thetaE_val_t Fq K E hE σ x).trans
    (congrArg (ιE K E) (thetaE_val_v Fq K E hE σ x)))

/-- **`uE` is `thetaE`-equivariant.** -/
theorem uE_smul (σ : Pi1 (Rfin (Kc Fq E) E) E) (y : maxUnram (Rfin (Kc Fq E) E) E) :
    uE Fq K E hE (σ y) = thetaE Fq K E hE σ (uE Fq K E hE y) := by
  apply Subtype.ext
  rw [thetaE_val, RingEquiv.symm_apply_apply, uE_val]

theorem uE_symm_smul (σ : Pi1 (Rfin (Kc Fq E) E) E) (x : maxUnram (Rfin Fq K) K) :
    (uE Fq K E hE).symm (thetaE Fq K E hE σ x) = σ ((uE Fq K E hE).symm x) := by
  rw [RingEquiv.symm_apply_eq, uE_smul, RingEquiv.apply_symm_apply]

/-! ### The chart of `E` over `∞` -/

/-- **The charts over `∞` agree**: `proChart(E) ≃+* proChart(K)`, `y ↦ uE y`. -/
def chartE : proChart (Rfin (Kc Fq E) E) E (Rinf (Kc Fq E) E) ≃+* proChart (Rfin Fq K) K (Rinf Fq K) where
  toFun y := ⟨uE Fq K E hE y.1, (isIntegral_chartK_iff Fq K _).2 (by
    rw [uE_val, isIntegral_iotaE_iff]
    exact (isIntegral_chartE_iff Fq K E _).1 y.2)⟩
  invFun x := ⟨(uE Fq K E hE).symm x.1, (isIntegral_chartE_iff Fq K E _).2 (by
    rw [← isIntegral_iotaE_iff Fq K E, uE_symm_val, AlgEquiv.apply_symm_apply]
    exact (isIntegral_chartK_iff Fq K _).1 x.2)⟩
  left_inv y := Subtype.ext ((uE Fq K E hE).symm_apply_apply y.1)
  right_inv x := Subtype.ext ((uE Fq K E hE).apply_symm_apply x.1)
  map_mul' a b := Subtype.ext (map_mul (uE Fq K E hE) a.1 b.1)
  map_add' a b := Subtype.ext (map_add (uE Fq K E hE) a.1 b.1)

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ShapData =====
section

/-!
# S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover

Generic part (`ShapGen`): two pro-charts with boundary data `D` (of `V`) and `D'` (of `U`), an isomorphism
`f : proChart(V) ≃+* proChart(U)` equivariant along an injective `r : π₁(U) →* π₁(V)` with `r⁻¹(Γ) = Γ_U`, and
"stabiliser in `Γ` ⇒ inertia" on `V`. Then `gπ`, `gxT` (from `D.cover`), `gJ` satisfy the three Shapiro
hypotheses `InertiaLift`, `DCover`, `DDisj` of `CurveCoh_ShapiroCone` for `H = range r`.

Concrete part (`ShapE`): `V = K`, `U = E ⊆ K_U` over `k' = Kc 𝔽_q E`, `f = chartE.symm`, `r = thetaE`:
`thetaE_mem_pi1geo_iff`, `thetaE_injective`, `stab_mem_inertia_K`, the objects `bdPiE`, `bdxE`, `bdJE` and
`shap_inertiaLift`, `shap_dCover`, `shap_dDisj`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section ShapGen

end ShapGen

section ShapE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

theorem thetaE_eq (σ : Pi1 (Rfin (Kc Fq E) E) E) :
    thetaE Fq K E hE σ = pi1Congr (maxUnram_rfin Fq K).symm (theta Fq[X] K E hE (pi1Kc Fq E σ)) := rfl

theorem thetaE_injective : Function.Injective (thetaE Fq K E hE) := by
  intro a b hab
  rw [thetaE_eq, thetaE_eq] at hab
  exact (pi1Kc Fq E).injective (theta_injective Fq[X] K E hE ((pi1Congr _).injective hab))

end ShapE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_BlockE =====
section

/-!
# S4-Lefschetz, L3d3b: the cover `E` of an open subgroup, in the `Rfin` chart

For an open `H ≤ π₁(U)` (`U = Spec Rfin`): `exists_E_of_open` gives a finite separable `E ⊆ K_U` with
`range thetaE = H`, every `τ ∈ H` fixing `E` and every point of `K_U` fixed by `H` lying in `E` (Galois
correspondence through `pi1Congr`). `thetaE_isFrobLift_iff` transports Frobenius lifts along `thetaE` at any level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section Val

end Val

section BlockE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- `range thetaE` is the `pi1Congr`-image of `range theta`. -/
theorem mem_range_thetaE_iff (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Algebra.IsSeparable K E] (hE : E ≤ maxUnram Fq[X] K) (τ : Pi1 (Rfin Fq K) K) :
    τ ∈ (thetaE Fq K E hE).range ↔ (pi1Congr (maxUnram_rfin Fq K).symm).symm τ ∈ (theta Fq[X] K E hE).range := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨pi1Kc Fq E σ, by rw [thetaE_eq, ContinuousMulEquiv.symm_apply_apply]⟩
  · rintro ⟨τ', hτ⟩
    refine ⟨(pi1Kc Fq E).symm τ', ?_⟩
    rw [thetaE_eq, ContinuousMulEquiv.apply_symm_apply, hτ, ContinuousMulEquiv.apply_symm_apply]

end BlockE

section FixGen

end FixGen

section CongrGen

end CongrGen

section EOpen

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- `range thetaE = H` from the `Fq[X]`-chart description. -/
theorem mem_range_thetaE_of (H : Subgroup (Pi1 (Rfin Fq K) K)) (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E] (hE : E ≤ maxUnram Fq[X] K)
    (hΔE : ∀ τ' : Pi1 Fq[X] K, τ' ∈ H.comap (pi1Congr (maxUnram_rfin Fq K).symm).toMulEquiv.toMonoidHom ↔
      ∀ x (hx : x ∈ E), τ' ⟨x, hE hx⟩ = ⟨x, hE hx⟩)
    (τ : Pi1 (Rfin Fq K) K) : τ ∈ (thetaE Fq K E hE).range ↔ τ ∈ H := by
  have he : pi1Congr (maxUnram_rfin Fq K).symm ((pi1Congr (maxUnram_rfin Fq K).symm).symm τ) = τ :=
    ContinuousMulEquiv.apply_symm_apply _ τ
  rw [mem_range_thetaE_iff, mem_range_theta, ← hΔE, mem_comap_pi1Congr, he]

/-- **The cover of an open subgroup**: `E` finite separable in `K_U` with `range thetaE = H`, `H` fixing `E`, and
the `H`-fixed points of `K_U` in `E`. -/
theorem exists_E_of_open (H : Subgroup (Pi1 (Rfin Fq K) K)) (hHo : IsOpen (H : Set (Pi1 (Rfin Fq K) K))) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram Fq[X] K) (_ : FiniteDimensional K E)
      (_ : Algebra.IsSeparable K E),
      (∀ τ, τ ∈ (thetaE Fq K E hE).range ↔ τ ∈ H) ∧
      (∀ τ ∈ H, ∀ y : maxUnram (Rfin Fq K) K, (y : AlgebraicClosure K) ∈ E → τ y = y) ∧
      (∀ y : maxUnram (Rfin Fq K) K, (∀ τ ∈ H, τ y = y) → (y : AlgebraicClosure K) ∈ E) := by
  obtain ⟨E, hE, hfd, hΔE, hfixE⟩ := exists_sub_fix Fq[X] K _
    (isOpen_comap_pi1Congr (maxUnram_rfin Fq K).symm H hHo)
  have hsep := isSeparable_of_le_maxUnram Fq[X] K E hE
  exact ⟨E, hE, hfd, hsep, mem_range_thetaE_of Fq K H E hE hΔE, fix_of_mem_H Fq K H E hE hΔE,
    mem_E_of_fix Fq K H E hfixE⟩

end EOpen

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_PtE =====
section

/-!
# S4-Lefschetz, L5c4b: a block cover `E` inside a finite level `L`, and the per-point block count

* `mem_range_thetaE_iff_fix`: `range thetaE` = the automorphisms of `K_U` fixing `E` pointwise;
* `resPt_mem_fix_iff`: `resPt x ∈ Gal(L/E) ↔ x` fixes `E`;
* `rfixE`: the `Gal(L/E)`-invariants of the integral closure of `R_fin` in `L`; `rfixEquiv : R_E ≃+* rfixE`;
* `kcInc`, `toStar`, `kappaE`: the constants of `E` in `K_U`, in `kStar`, in `rfixE`;
* `frob_apply_kStar`: a normalized Frobenius acts on `kStar` as `x ↦ x^Q`;
* `hGH_ptE`, `hcond_ptE`, `hRpG_ptE`, `hRpD_ptE`: the hypotheses of `card_fixed_blk_lift`;
* `card_pt_blk`: the `k_E`-points of `R_E` over a point `u` of `U` = `#{p ∈ π(Γ) | (p a)⁻¹ π(F_u) (p a) = γ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a

section PtE

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- `range thetaE` = the automorphisms of `K_U` fixing `E` pointwise. -/
theorem mem_range_thetaE_iff_fix (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Algebra.IsSeparable K E] (hE : E ≤ maxUnram Fq[X] K) (τ : Pi1 (Rfin Fq K) K) :
    τ ∈ (thetaE Fq K E hE).range ↔
      ∀ y : maxUnram (Rfin Fq K) K, (y : AlgebraicClosure K) ∈ E → τ y = y := by
  have he : pi1Congr (maxUnram_rfin Fq K).symm ((pi1Congr (maxUnram_rfin Fq K).symm).symm τ) = τ :=
    ContinuousMulEquiv.apply_symm_apply _ τ
  rw [mem_range_thetaE_iff, mem_range_theta]
  constructor
  · intro h y hy
    have h2 := pi1Congr_fix Fq K E hE _ h y hy
    rw [he] at h2
    exact h2
  · intro h x hx
    apply Subtype.ext
    have hx' : x ∈ maxUnram (Rfin Fq K) K := le_maxUnram_rfin_ptE Fq K hE hx
    have hv := pi1Congr_val (maxUnram_rfin Fq K).symm ((pi1Congr (maxUnram_rfin Fq K).symm).symm τ)
      ⟨x, hE hx⟩ ⟨x, hx'⟩ rfl
    rw [he, h ⟨x, hx'⟩ hx] at hv
    exact hv.symm

variable {K}

section RFix

end RFix

section Hyp

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e)
variable {E L : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [Algebra.IsSeparable K E]

variable (hEL : E ≤ L) [FiniteDimensional K L] [IsGalois K L]

variable (hE : E ≤ maxUnram Fq[X] K) (hLU : L ≤ maxUnram (Rfin Fq K) K)
variable {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
variable {φ c0 : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
  (hc0 : c0 ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq)) {m : ℕ} (hm : 0 < m)
  [NeZero ((Fintype.card Fq ^ m) ^ Fintype.card Gf - 1)] {ζ : maxUnram (Rfin Fq K) K}
  (hζ : IsPrimitiveRoot ζ ((Fintype.card Fq ^ m) ^ Fintype.card Gf - 1))
  (hblk : ∀ τ, τ ∈ (thetaE Fq K E hE).range ↔ τ ∈ blkH π (c0⁻¹ * φ⁻¹ ^ m) ζ hζ)

include hφ hc0 hm hblk in
/-- `hΓH`: for geometric `y`, `resPt y ∈ Gal(L/E) ↔ π y = 1`. -/
theorem hGH_ptE (y : Pi1 (Rfin Fq K) K) (hy : y ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq)) :
    resPt (Rfin Fq K) K hLU y ∈ galLE hEL ↔ π y = 1 := by
  rw [resPt_mem_fix_iff Fq hEL hLU, ← mem_range_thetaE_iff_fix Fq K E hE y, hblk]
  exact mem_blkH_geo_iff π _ ζ Fintype.one_lt_card hm (fun x hx => ginv_apply hφ hc0 m x hx) hζ hy

include hφ hc0 hm hblk in
/-- `hcond`: for geometric `y` and `F ζ = ζ^(q^m)`, the conjugate `y⁻¹ F y` lies in `Gal(L/E)` (after `resPt`) iff
`(π y a)⁻¹ π F (π y a) = γ`. -/
theorem hcond_ptE {a γ : Gf} (hπg : π (c0⁻¹ * φ⁻¹ ^ m) = a * γ⁻¹ * a⁻¹) (F : Pi1 (Rfin Fq K) K)
    (hFζ : F ζ = ζ ^ (Fintype.card Fq ^ m)) (y : Pi1 (Rfin Fq K) K)
    (hy : y ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq)) :
    (resPt (Rfin Fq K) K hLU y)⁻¹ * resPt (Rfin Fq K) K hLU F * resPt (Rfin Fq K) K hLU y ∈ galLE hEL ↔
      (π y * a)⁻¹ * π F * (π y * a) = γ := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hg : ∀ x : maxUnram (Rfin Fq K) K, IsConst (Fintype.card Fq) x →
      (c0⁻¹ * φ⁻¹ ^ m)⁻¹ x = x ^ (Fintype.card Fq ^ m) := fun x hx => ginv_apply hφ hc0 m x hx
  have hζc : IsConst (Fintype.card Fq) ζ := isConst_zeta (Gf := Gf) hq2 hm hζ
  have hζc' : IsConst (Fintype.card Fq) (ζ ^ (Fintype.card Fq ^ m)) := isConst_pow_ptE _ hζc
  have hxζ : (y⁻¹ * F * y) ζ = (c0⁻¹ * φ⁻¹ ^ m)⁻¹ ζ := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_pi1geo _ _ _ y).1 hy ζ hζc, hFζ,
      (mem_pi1geo _ _ _ y⁻¹).1 (inv_mem hy) _ hζc', hg ζ hζc]
  rw [← map_inv, ← map_mul, ← map_mul, resPt_mem_fix_iff Fq hEL hLU,
    ← mem_range_thetaE_iff_fix Fq K E hE (y⁻¹ * F * y), hblk,
    mem_blkH_of_ginv_iff π _ ζ hq2 hm hg hζ hxζ, map_mul, map_mul, map_inv, map_inv, hπg,
    show (π y * a)⁻¹ * π F * (π y * a) = a⁻¹ * ((π y)⁻¹ * π F * π y) * a by group,
    conj_eq_iff_ptE ((π y)⁻¹ * π F * π y) a γ, show (a * γ⁻¹ * a⁻¹)⁻¹ = a * γ * a⁻¹ by group]

include hφ hc0 hm hblk in
/-- `hRpD`: an automorphism of `L` satisfying the normalization is `resPt y * h` with `y` geometric and
`h ∈ Gal(L/E)`. -/
theorem hRpD_ptE {n : ℕ} (hcard : Fintype.card (Kc Fq E) = Fintype.card Fq ^ m) (hmn : m ∣ n)
    (hQ : 1 < p ^ (e * n)) {Ω : Type} [Field Ω] (ιS : kStar (Rfin Fq K) K hq n →+* Ω)
    (w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω) (hwι : ∀ x, w (incStar (Rfin Fq K) K hq n hQ x) = ιS x)
    (x : L ≃ₐ[K] L) (hx : ∀ c, ptResE Fq hEL Ω (w.comp (jPt (Rfin Fq K) K hLU)) x (kappaE Fq hEL c) =
      ιS (toStar Fq hq (hEL.trans hLU) hcard hmn c)) :
    ∃ y ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq), ∃ h ∈ galLE hEL, x = resPt (Rfin Fq K) K hLU y * h := by
  obtain ⟨x', rfl⟩ := resPt_surjective (Rfin Fq K) K hLU x
  have hEU : E ≤ maxUnram (Rfin Fq K) K := hEL.trans hLU
  have hfix : ∀ c : Kc Fq E, x' (kcInc Fq hEU c) = kcInc Fq hEU c := by
    intro c
    have hmem : x' (kcInc Fq hEU c) ∈ kStar (Rfin Fq K) K hq n := by
      rw [mem_kStar, ← map_pow]
      exact congrArg x' ((mem_kStar _ _ hq n _).1 (toStar Fq hq hEU hcard hmn c).2)
    have h1 : x' • incStar (Rfin Fq K) K hq n hQ (toStar Fq hq hEU hcard hmn c) =
        incStar (Rfin Fq K) K hq n hQ ⟨x' (kcInc Fq hEU c), hmem⟩ := Subtype.ext rfl
    have h2 : w (jPt (Rfin Fq K) K hLU (resPt (Rfin Fq K) K hLU x' •
        algebraMap (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) (kappaE Fq hEL c))) =
          ιS (toStar Fq hq hEU hcard hmn c) := hx c
    have h3 := jPt_smul (Rfin Fq K) K hLU x'
      (algebraMap (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) (kappaE Fq hEL c))
    have h4 : w (x' • jPt (Rfin Fq K) K hLU
        (algebraMap (rfixE Fq hEL) (integralClosure (Rfin Fq K) L) (kappaE Fq hEL c))) =
          ιS (toStar Fq hq hEU hcard hmn c) := (congrArg w h3).symm.trans h2
    rw [jPt_kappaE Fq hq hEL hLU hcard hmn hQ c, h1, hwι] at h4
    exact congrArg Subtype.val (ιS.injective h4)
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  obtain ⟨j, z0, hz0, nn, hnn, hdec⟩ := CupDuality.exists_frobPow_mul hφ _ (isOpen_fixRestrict hLU) x'
  have hnnF := (mem_fixRestrict_iff hLU nn).1 hnn
  have hcL : ∀ c : Kc Fq E, ((kcInc Fq hEU c : maxUnram (Rfin Fq K) K) : AlgebraicClosure K) ∈ L :=
    fun c => hEL (c : E).2
  have hpowj : ∀ c : Kc Fq E, kcInc Fq hEU c ^ (Fintype.card Fq ^ j) = kcInc Fq hEU c := by
    intro c
    have hcst := isConst_kcInc Fq hEU hm hcard c
    have h1 := hfix c
    rw [hdec, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hnnF _ (hcL c), (mem_pi1geo _ _ _ z0).1 hz0 _ hcst,
      frob_pow_apply hφ hcst j] at h1
    exact h1
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := (Kc Fq E)ˣ)
  have hord : orderOf g0 = Fintype.card Fq ^ m - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  have hprim : IsPrimitiveRoot (kcInc Fq hEU (g0 : Kc Fq E)) (Fintype.card Fq ^ m - 1) := by
    have h1 := IsPrimitiveRoot.orderOf g0
    rw [hord] at h1
    exact (IsPrimitiveRoot.coe_units_iff.2 h1).map_of_injective (kcInc Fq hEU).injective
  obtain ⟨t, rfl⟩ : m ∣ j := dvd_of_pow_fix hq2 hm hprim (hpowj _)
  have hg : ∀ v : maxUnram (Rfin Fq K) K, IsConst (Fintype.card Fq) v →
      (c0⁻¹ * φ⁻¹ ^ m)⁻¹ v = v ^ (Fintype.card Fq ^ m) := fun v hv => ginv_apply hφ hc0 m v hv
  refine ⟨φ ^ (m * t) * z0 * ((c0⁻¹ * φ⁻¹ ^ m)⁻¹ ^ t)⁻¹, ?_,
    resPt (Rfin Fq K) K hLU ((c0⁻¹ * φ⁻¹ ^ m)⁻¹ ^ t * nn), ?_, ?_⟩
  · rw [mem_pi1geo]
    intro v hv
    have hv' : IsConst (Fintype.card Fq) (((c0⁻¹ * φ⁻¹ ^ m)⁻¹ ^ t)⁻¹ v) := hv.map _
    have hback : ((c0⁻¹ * φ⁻¹ ^ m)⁻¹ ^ t) (((c0⁻¹ * φ⁻¹ ^ m)⁻¹ ^ t)⁻¹ v) = v := by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_pi1geo _ _ _ z0).1 hz0 _ hv', frob_pow_apply hφ hv' (m * t),
      pow_mul, ← ginv_pow_apply (c0⁻¹ * φ⁻¹ ^ m) _ hg hv' t]
    exact hback
  · rw [resPt_mem_fix_iff Fq hEL hLU,
      ← mem_range_thetaE_iff_fix Fq K E hE ((c0⁻¹ * φ⁻¹ ^ m)⁻¹ ^ t * nn)]
    have hgr : c0⁻¹ * φ⁻¹ ^ m ∈ (thetaE Fq K E hE).range := (hblk _).2 (g_mem_blkH π _ ζ hζ)
    have hnr : nn ∈ (thetaE Fq K E hE).range :=
      (mem_range_thetaE_iff_fix Fq K E hE nn).2 fun v hv => hnnF v (hEL hv)
    exact mul_mem (pow_mem (inv_mem hgr) t) hnr
  · rw [← map_mul, hdec]
    congr 1
    group

end Hyp

end PtE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CurveTr1 =====
section

/-!
# S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups

For a finite `E ⊆ K_U` (constant field `k' = Kc Fq E`), with `H = range thetaE ≤ π₁(U)`:

* `isOpen_range_theta`, `isOpen_range_thetaE`: `H` is open;
* `thE : π₁(E) ≃ₜ* H` (compact to Hausdorff), `eE : π₁^geo(E) ≃ₜ* Γ ∩ H` (its restriction);
* `intwE`, `intwIE`: `eE` intertwines the trivial coefficients and the boundary inertia (`bdJE`);
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section RangeOpen

end RangeOpen

section CurveTr

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

/-- `H = range thetaE` is open in `π₁(U)`. -/
theorem isOpen_range_thetaE : IsOpen ((thetaE Fq K E hE).range : Set (Pi1 (Rfin Fq K) K)) := by
  have h1 : ((thetaE Fq K E hE).range : Set (Pi1 (Rfin Fq K) K)) =
      (pi1Congr (maxUnram_rfin Fq K).symm).symm ⁻¹' ((theta Fq[X] K E hE).range : Set (Pi1 Fq[X] K)) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_range]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨pi1Kc Fq E σ, by rw [thetaE_eq, ContinuousMulEquiv.symm_apply_apply]⟩
    · rintro ⟨τ, hτ⟩
      refine ⟨(pi1Kc Fq E).symm τ, ?_⟩
      rw [thetaE_eq, ContinuousMulEquiv.apply_symm_apply, hτ, ContinuousMulEquiv.apply_symm_apply]
  rw [h1]
  exact (isOpen_range_theta Fq[X] K E hE).preimage (pi1Congr (maxUnram_rfin Fq K).symm).symm.continuous

/-- `π₁(E) ≃* range thetaE`. -/
def thEq : Pi1 (Rfin (Kc Fq E) E) E ≃* (thetaE Fq K E hE).range :=
  MonoidHom.ofInjective (thetaE_injective Fq K E hE)

theorem thEq_coe (σ : Pi1 (Rfin (Kc Fq E) E) E) :
    ((thEq Fq K E hE σ : (thetaE Fq K E hE).range) : Pi1 (Rfin Fq K) K) = thetaE Fq K E hE σ := rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- **`π₁(E) ≃ₜ* range thetaE`** (compact to Hausdorff). -/
def thE : Pi1 (Rfin (Kc Fq E) E) E ≃ₜ* (thetaE Fq K E hE).range :=
  have hc : Continuous (thEq Fq K E hE) := continuous_induced_rng.2 (thetaE_continuous Fq K E hE)
  have : T2Space (Pi1 (Rfin Fq K) K) := krullTopology_t2
  { thEq Fq K E hE with
    continuous_toFun := hc
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := (thEq Fq K E hE).toEquiv) hc).symm.continuous }

theorem thE_coe (σ : Pi1 (Rfin (Kc Fq E) E) E) :
    ((thE Fq K E hE σ : (thetaE Fq K E hE).range) : Pi1 (Rfin Fq K) K) = thetaE Fq K E hE σ := rfl

theorem thE_symm_coe (y : (thetaE Fq K E hE).range) :
    thetaE Fq K E hE ((thE Fq K E hE).symm y) = (y : Pi1 (Rfin Fq K) K) := by
  have h := congrArg Subtype.val ((thE Fq K E hE).apply_symm_apply y)
  exact h

end CurveTr

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CurveTr2 =====
section

/-!
# S4-Lefschetz, L4i part 2b: Frobenius traces on `H¹_c` of a cover `E ⊆ K_U` inside `π₁(U)`

* `trace_cover_eq`: `Tr(F^m | H¹_c(E))` (true Frobenius data of `E`) equals the trace on `H¹_c(Γ ∩ H; Λ)`
  (`H = range thetaE`) with the Frobenius data `rangeElt`/`geoLift` of the Shapiro setting;
* **`trace_cover_sub`**: inside any ambient `G' = H·Γ`, `Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ))` with the true
  Frobenius data of `U` at `thetaE ψ` equals `Tr(F^m | H¹_c(E))` with the true data of `E` at `ψ`
  (stated with the trace definitions `trH1Sub` / `trH1E`).

Big intermediate statements are `private` and the headline is stated through `def`s: the olean export step
(`LibrarySuggestions` symbol frequencies) folds over the type of every public theorem, and on the unwrapped
statements of this file it ran for hours (session 16).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section BdryTr

end BdryTr

section CurveTr2

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

theorem thEq_eq_rangeElt (ψ : Pi1 (Rfin (Kc Fq E) E) E) :
    thEq Fq K E hE ψ = rangeElt (thetaE Fq K E hE) ψ := Subtype.ext rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- `Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ))` (`H = range thetaE`) with the true Frobenius data of `U`
at `thetaE ψ`. -/
def trH1Sub (N : ℕ) {G' : Subgroup (Pi1 (Rfin Fq K) K)}
    (hΓ : pi1geo (Rfin Fq K) K (Fintype.card Fq) ≤ G') (hH : (thetaE Fq K E hE).range ≤ G')
    (ψ : Pi1 (Rfin (Kc Fq E) E) E) (m : ℕ) : ZMod N :=
  LinearMap.trace (ZMod N) _ (frobH1c (pushRep ((thetaE Fq K E hE).range.subgroupOf G')
      ((Representation.trivial (ZMod N) (thetaE Fq K E hE).range (ZMod N)).comp
        (downH (thetaE Fq K E hE).range G')))
      (geoU (pi1geo (Rfin Fq K) K (Fintype.card Fq)) G') (fun s => ((bdryInf Fq K).inertia s).subgroupOf G')
      ((upH hH (rangeElt (thetaE Fq K E hE) ψ) : (thetaE Fq K E hE).range.subgroupOf G') : G')
      (trueTau (bdryInf Fq K) (thetaE Fq K E hE ψ))
      (fun s => liftΓ hΓ (trueH (bdryInf Fq K) (thetaE Fq K E hE ψ) s))
      (bdryCompat_sub hΓ (upH hH (rangeElt (thetaE Fq K E hE) ψ) : G') _ _
        (trueCompat (bdryInf Fq K) (thetaE Fq K E hE ψ))) ^ m)

end CurveTr2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_CoverLef =====
section

/-!
# S4-Lefschetz, L4 assembly: the Lefschetz formula of a cover `E ⊆ K_U`, read inside `π₁(U)`

For a finite separable `E/K` inside `K_U` with full constant field `k' = Kc Fq E`, an ambient `G' = H·Γ`
(`H = range thetaE`) and a Frobenius lift `φ` of `E` over `k'`:
`Tr(F^m | H²_c(Γ ∩ G'; Ind_H^{G'} Λ)) - Tr(F^m | H¹_c(Γ ∩ G'; Ind_H^{G'} Λ)) = #(Spec R_E)(𝔽_{q'^m})`,
with `F` the Frobenius at `thetaE φ⁻¹` (true boundary data of `U`) and `χ = #k'` on `H²_c`.

* `hlq_Kc`: `l ∤ q ⇒ l ∤ #k'`; `exists_cosetReps_E`; `trH2Sub` (the `H²_c` trace on the `G'` side);
* **`lefschetz_cover`** (CP4 on `E` + `trace_cover_sub` + `trace_frobH2c_ind`), stated with `trH2Sub` /
  `trH1Sub` (the olean export step folds over every public theorem type: keep them small).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a CupDuality Representation

section CoverLef

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Algebra.IsSeparable K E]
  (hE : E ≤ maxUnram Fq[X] K)

/-- Coset representatives of `(Γ ∩ H) \ Γ` exist (`H = range thetaE` is open, `Γ` is compact). -/
theorem exists_cosetReps_E :
    Nonempty (CosetReps (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (thetaE Fq K E hE).range) := by
  have ho : IsOpen (((thetaE Fq K E hE).range.subgroupOf (pi1geo (Rfin Fq K) K (Fintype.card Fq)) :
      Subgroup (pi1geo (Rfin Fq K) K (Fintype.card Fq))) : Set (pi1geo (Rfin Fq K) K (Fintype.card Fq))) :=
    (isOpen_range_thetaE Fq K E hE).preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have := Subgroup.finiteIndex_of_finite_quotient
    (H := (thetaE Fq K E hE).range.subgroupOf (pi1geo (Rfin Fq K) K (Fintype.card Fq)))
  exact exists_cosetReps _ _

end CoverLef

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPD2_A_H0c =====
section

/-!
# S4-EtPD2-A (P13-D1, degree 0): `H^0_c(U, G) = 0` for lisse `G` on an open `U ⊊ P¹`

For `j : Spec A ⟶ P¹_k` an open immersion with nonempty boundary and `G` lisse on `Spec A`:
`H^0_c(U, G) ↪ H^0(P¹, j_* G)` (`cmp_injective_zero`), its image is `ker toQ` (`cmp_exact`), and
`α₁ ∘ toQ = h0ToBdry ∘ α₀` (`sq1`) with `α₀` injective and `h0ToBdry` injective (nonempty boundary).

* `alpha0_injective`, `P1.hc_zero_eq_zero_lisse`, `P1.subsingleton_hc_zero_lisse`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtCompact.CurveHn

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

section

end

theorem P1.subsingleton_hc_zero_lisse (hG : IsLisse Λ G) [Nonempty (Bd j)] :
    Subsingleton ((P1.cptOf j).Hc Λ Set.univ G 0) :=
  ⟨fun x y => (P1.hc_zero_eq_zero_lisse j hG x).trans (P1.hc_zero_eq_zero_lisse j hG y).symm⟩

end RamanujanPetersson.EtPD2A

end

end


