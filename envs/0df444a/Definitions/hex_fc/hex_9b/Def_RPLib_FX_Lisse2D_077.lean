-- Prove2me | Definitions.hex_fc.hex_9b.Def_RPLib_FX_Lisse2D_077
-- name    : RPLib_FX_Lisse2D_077
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:45:31.612937+00:00
-- url     : https://prove2.me/theorems/fc9bc238-300e-57e4-a349-aba15eb42d5b
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 077
-- statement:
--   File 077 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
--   * `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
--   * `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
--   * `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
--   * `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
--   * `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
--   * `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
--   * `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
--   * `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
--   * `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
--   * `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
--   * `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
--   * `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
--   * `S4.Def_RP_JacComplete_AJSurj`: The Jacobian (unit S4-JacComplete), part `AJSurj` (L19 route AJ: K-point surjectivity of `Σ [Q_i] - g [P0]`)
--   * `S4.Def_RP_JacSymB_Exist`: S4-JacSymB, file H2c': `Sym^g X → Spec k` is universally closed and proper (L12)
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
--   * `S4.Def_RP_JacSymB_Reg`: S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)
--   * `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
--   * `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
--   * `S4.Def_RP_Cone_H2`: S4-PD (4): the cone's `H²` is `H²_c = M_Γ`, with Frobenius
--   * `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
--   * `S4.Def_RP_GOS_C_SWB`: S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor
--   * `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
--   * `S4.Def_RP_GOS_B_GCnt`: S4-GOS-B, part GCnt: subgroup sums of the point counts on the concrete cover (O6c)
--   * `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_22.hex_00.Def_RPLib_FX_Lisse2D_075
import Definitions.hex_3c.hex_65.Def_RPLib_FX_Lisse2D_076

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 077

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.Places_C`: 8. Functions without poles are constants
* `S3.RR_C`: Riemann-Roch, part C: the concrete instance for function fields
* `S3.RR_D`: Riemann-Roch, part D: the pole-divisor family and constant field extensions
* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S3.SB_GalB`: S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`
* `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_EtCompact_PushBC`: S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart
* `S4.Def_RP_PicDescent_D3`: S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`
* `S4.Def_RP_PicDescent_D4a`: S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic
* `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_Kummer_PicMap`: S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`
* `S4.Def_RP_CP4a_BdryInf`: S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`
* `S4.Def_RP_JacRRFam_E`: Places over an arbitrary field, part E: function fields over `K` and the product formula
* `S4.Def_RP_JacRRFam_F`: Places over an arbitrary field, part F: divisors, the product formula, the constant field
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacComplete_GenF`: The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_JacChunkB_Mul`: Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`
* `S4.Def_RP_JacChunkB_Inv`: Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point
* `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
* `S4.Def_RP_JacSymB_Cover`: S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)
* `S4.Def_RP_JacSymB_Sep`: S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)
* `S4.Def_RP_JacComplete_AJSurj`: The Jacobian (unit S4-JacComplete), part `AJSurj` (L19 route AJ: K-point surjectivity of `Σ [Q_i] - g [P0]`)
* `S4.Def_RP_JacSymB_Exist`: S4-JacSymB, file H2c': `Sym^g X → Spec k` is universally closed and proper (L12)
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_IntersectB_Pen9`: S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)
* `S4.Def_RP_JacSymB_Reg`: S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)
* `S4.Def_RP_ThetaCube_Rank`: S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
* `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_Lefschetz_ChartE2`: S4-Lefschetz L4g part 2: the chart over `∞` of a finite subcover
* `S4.Def_RP_Cone_H2`: S4-PD (4): the cone's `H²` is `H²_c = M_Γ`, with Frobenius
* `S4.Def_RP_Lefschetz_CurveTr1`: S4-Lefschetz, L4i part 2a: `π₁(E)` and `π₁^geo(E)` inside `π₁(U)` as topological groups
* `S4.Def_RP_GOS_C_SWB`: S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor
* `S4.Def_RP_GOS_B_Scl`: S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)
* `S4.Def_RP_GOS_B_GCnt`: S4-GOS-B, part GCnt: subgroup sums of the point counts on the concrete cover (O6c)
* `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
-/

set_option autoImplicit false

-- ===== S3.RR_B =====
section

/-!
# Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem

Abstract setting of part A (`RamanujanPetersson.RR.Data` with `Data.Axioms`).  Following
Stichtenoth ch. 1.4-1.5 (with `Fq`-dimensions and `Fq`-degrees; `ℓ 0 = [k : Fq]` for the full
constant field `k`, so the classical statements are the case `ℓ 0 = 1`):

* `ell_eq_zero_of_degD_neg`, `defect_le` (Riemann's bound), `gamma = max_D (deg D - ℓ D)`;
* `rI_adeles`: `[A : A(D) + F] = q ^ iota D` with `iota D = ℓ D - deg D + γ`; `genus = iota 0`;
* Weil differentials `Omega D` (linear forms on the adeles vanishing on `A(D) + F`), the `F`-action
  `wsmul`, `finrank_Omega : dim Ω(D) = iota D`, one-dimensionality over `F`
  (`exists_eq_wsmul`, `exists_weilDiff_ne_zero`), the divisor of a differential (`exists_divisor`);
* `riemannRoch`: `ℓ D - ℓ (W - D) = deg D + ℓ 0 - g` for a canonical divisor `W`, and the
  corollaries `ell_canonical`, `degD_canonical`, `ell_eq_of_large_degD`, `ell_le_degD_add`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

section General

/-! ### Definitions -/

/-! ### Weil differentials -/

end General

/-! ### Results under the axioms -/

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] [Fintype Fq] {d : Data Fq F ι}

theorem defect_eq_gamma (hd : d.Axioms) {D0 D : ι →₀ ℤ} (h0 : d.degD D0 - d.ell D0 = d.gamma)
    (h : D0 ≤ D) : d.degD D - d.ell D = d.gamma := by
  have h1 := (ell_sub_le hd.1 h).1
  have h2 := defect_le_gamma hd D
  linarith

theorem iota_eq (hd : d.Axioms) (D : ι →₀ ℤ) : (d.iota D : ℤ) = d.ell D - d.degD D + d.gamma := by
  have := defect_le_gamma hd D
  unfold iota; omega

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S3.Places_B =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 4. Function fields over `Fq`: the two rings of places -/

section FunctionFieldSetup

/-! ### Norm bridge -/

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

/-- **Product formula**: a nonzero function has as many zeros as poles, counted with degrees. -/
theorem deg_div {f : F} (hf : f ≠ 0) : Divisor.deg (div f : Divisor Fq F) = 0 := by
  rw [div, Divisor.deg_sumElim]
  exact degS_fin_add_degS_inf Fq F hf

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

end ConstantField

/-! ## 7. Places of bounded degree; points with values in finite extensions of `Fq` -/

section FiniteFields

end FiniteFields

section PointCount

end PointCount

section FunctionFieldCount

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem finite_place_deg_eq (d : ℕ) : {P : Place Fq F | P.deg = d}.Finite := by
  have h1 := finite_deg_eq_of Fq (fun N hN => X_pow_ne_self Fq F hN) d
  have h2 := finite_deg_eq_of Fq (fun N hN => piInf_pow_ne_self Fq F hN) d
  refine ((h1.image Sum.inl).union (h2.image Sum.inr)).subset ?_
  rintro (P | P) hP
  · exact Or.inl ⟨P, hP, rfl⟩
  · exact Or.inr ⟨P, hP, rfl⟩

end FunctionFieldCount

end RamanujanPetersson.Places

end

end

-- ===== S3.Places_C =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 8. Functions without poles are constants -/

section Valuation

end Valuation

section NoPoles

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- Multiplying by a nonzero constant does not change orders. -/
theorem ord_const_mul {c f : F} (hc : c ∈ constField Fq F) (hc0 : c ≠ 0) (hf : f ≠ 0) (P : Place Fq F) :
    P.ord (c * f) = P.ord f := by
  rw [P.ord_mul hc0 hf, ord_eq_zero_of_mem_constField Fq F hc hc0, zero_add]

end NoPoles

/-! ## 9. Degree-one places of a constant field extension -/

section ConstantFieldExtension

end ConstantFieldExtension

end RamanujanPetersson.Places

end

end

-- ===== S3.RR_C =====
section

/-!
# Riemann-Roch, part C: the concrete instance for function fields

The abstract axioms of `RR_A` (`Data.Axioms`) hold for the places of a function field
`F / Fq` (unit S3-Places): the local index `[ball (n+1) : ball n] = q ^ deg P` (generic
Dedekind lemma `relIndex_ballG`), the product formula, `L(0)` = constants, and the Riemann
input with `B` the pole divisor of `x` and `C` the pole divisor of an integral basis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

/-! ### The local index at a place of a Dedekind domain -/

section LocalIndex

end LocalIndex

/-! ### The data of a function field -/

section FunctionField

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

variable (Fq F)

variable {Fq F}

theorem ffData_degD (D : Places.Divisor Fq F) : (ffData Fq F).degD D = D.deg := rfl

theorem ffData_localIndex (P : Places.Place Fq F) (n : ℤ) :
    rI ((ffData Fq F).ball P n) ((ffData Fq F).ball P (n + 1)) =
      Fintype.card Fq ^ (ffData Fq F).deg P := by
  unfold rI
  rcases P with P | P
  · have e : ∀ m : ℤ, ((ffData Fq F).ball (Sum.inl P) m).toAddSubgroup = ballG P m :=
      fun m => AddSubgroup.ext fun _ => Iff.rfl
    rw [e, e, relIndex_ballG, Places.card_residue_eq Fq]; rfl
  · have e : ∀ m : ℤ, ((ffData Fq F).ball (Sum.inr P) m).toAddSubgroup = ballG P m :=
      fun m => AddSubgroup.ext fun _ => Iff.rfl
    rw [e, e, relIndex_ballG, Places.card_residue_eq Fq]; rfl

end FunctionField

/-! ### The Riemann input -/

section RiemannInput

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The sum of the pole divisors of the integral basis. -/
noncomputable def poleC : Places.Divisor Fq F :=
  ∑ k, ((-(ffData Fq F).div (algebraMap (Places.Rfin Fq F) F (bas Fq F k))) ⊔ 0)

variable {Fq F}

theorem poleB_nonneg : 0 ≤ poleB Fq F := le_sup_right

theorem poleC_nonneg : 0 ≤ poleC Fq F := Finset.sum_nonneg fun _ _ => le_sup_right

theorem poleB_eq : poleB Fq F = Finsupp.sumElim 0 (-(Places.divS (Places.Rinf Fq F) (xF Fq F))) := by
  ext P
  have hv : ffv Fq F P (xF Fq F) ≠ 0 := (Valuation.ne_zero_iff _).2 xF_ne_zero
  rw [poleB, Finsupp.sup_apply, Finsupp.neg_apply, Data.div_apply, ffData_v, neg_neg,
    Finsupp.coe_zero, Pi.zero_apply]
  rcases P with P | P
  · rw [Finsupp.sumElim_inl, Finsupp.coe_zero, Pi.zero_apply]
    exact sup_eq_right.2 ((log_nonpos_iff' hv).2 (ffv_xF_inl P))
  · rw [Finsupp.sumElim_inr, Finsupp.neg_apply, Places.divS_apply,
      sup_eq_left.2 ((log_nonneg_iff' hv).2 (one_le_ffv_xF_inr P)), Places.ord, neg_neg]
    rfl

theorem ffv_bas_le (k : Module.Free.ChooseBasisIndex Fq[X] (Places.Rfin Fq F)) (P : Places.Place Fq F) :
    (ffData Fq F).v P (algebraMap (Places.Rfin Fq F) F (bas Fq F k)) ≤ exp (poleC Fq F P) := by
  have hbk : algebraMap (Places.Rfin Fq F) F (bas Fq F k) ≠ 0 := fun h =>
    (bas Fq F).ne_zero k (Subtype.ext h)
  rw [(ffData Fq F).v_eq_exp hbk P, exp_le_exp, poleC, Finsupp.finsetSum_apply]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ((-(ffData Fq F).div
    (algebraMap (Places.Rfin Fq F) F (bas Fq F k))) ⊔ 0) P)
    (fun k _ => by rw [Finsupp.sup_apply]; exact le_sup_right) (Finset.mem_univ k))
  rw [Finsupp.sup_apply, Finsupp.neg_apply]
  exact le_sup_left

end RiemannInput

/-! ### Riemann-Roch for function fields -/

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem mem_LF {D : Places.Divisor Fq F} {f : F} (hf : f ≠ 0) :
    f ∈ LF Fq F D ↔ 0 ≤ Places.div f + D := by
  rw [(ffData Fq F).mem_LD_iff_div hf, ffData_div]

theorem genusF_eq_iota : genusF Fq F = (ffData Fq F).iota 0 := rfl

theorem isCanonicalF_add_div {W : Places.Divisor Fq F} (hW : IsCanonicalF Fq F W) {x : F}
    (hx : x ≠ 0) : IsCanonicalF Fq F (W + Places.div x) := by
  have := (ffData Fq F).isCanonical_add_div hW hx
  rwa [ffData_div] at this

/-! #### The classical statements (full constant field `Fq`, so `ℓ(0) = 1`) -/

section FullConstantField

end FullConstantField

end Concrete

end RamanujanPetersson.RR


end

-- ===== S3.RR_D =====
section

/-!
# Riemann-Roch, part D: the pole-divisor family and constant field extensions

For the separating element `x` with pole divisor `B`, `L(n B) = Rfin ∩ x ^ n Rinf`
(`mem_LF_poleB`). For a constant field extension `F' / L` of `F / Fq` (given in coordinates by an
`Fq`-basis `c` of `L`: the images of `c` form an `F`-basis of `F'`, both rings of integers are spanned
coordinatewise, and `x` is kept), `ℓ'(n B') = ℓ(n B)` for every `n`; hence `ℓ'(0) = ℓ(0)`,
`deg B' = deg B`, the genus is invariant (`IsConstExt.genusF_eq`) and a full constant field stays full.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.RR

section PoleFamily

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem poleB_inl (P : HeightOneSpectrum (Places.Rfin Fq F)) : poleB Fq F (Sum.inl P) = 0 := by
  have hv : ffv Fq F (Sum.inl P) (xF Fq F) ≠ 0 := (Valuation.ne_zero_iff _).2 xF_ne_zero
  rw [poleB, Finsupp.sup_apply, Finsupp.neg_apply, Data.div_apply, ffData_v, neg_neg,
    Finsupp.coe_zero, Pi.zero_apply]
  exact sup_eq_right.2 ((log_nonpos_iff' hv).2 (ffv_xF_inl P))

theorem poleB_inr (P : HeightOneSpectrum (Places.Rinf Fq F)) :
    poleB Fq F (Sum.inr P) = log (P.valuation F (xF Fq F)) := by
  have hv : ffv Fq F (Sum.inr P) (xF Fq F) ≠ 0 := (Valuation.ne_zero_iff _).2 xF_ne_zero
  rw [poleB, Finsupp.sup_apply, Finsupp.neg_apply, Data.div_apply, ffData_v, neg_neg,
    Finsupp.coe_zero, Pi.zero_apply]
  exact sup_eq_left.2 ((log_nonneg_iff' hv).2 (one_le_ffv_xF_inr P))

end PoleFamily

section ConstantFieldExtension

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (L : Type*) [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable (F' : Type*) [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']

variable {Fq L}
variable {ι : Type*} [Fintype ι]

variable {F F'}
variable {c : Module.Basis ι Fq L}

/-- The coordinate isomorphism `L(D)^ι ≃ L'(D')` (over `Fq`) for a pair of divisors whose
Riemann-Roch spaces correspond coordinatewise. -/
noncomputable def IsConstExt.psi (_h : IsConstExt Fq F L F' c) {D : Places.Divisor Fq F}
    {D' : Places.Divisor L F'}
    (hD : ∀ f : ι → F, coordMap F F' c f ∈ LF L F' D' ↔ ∀ j, f j ∈ LF Fq F D) :
    (ι → LF Fq F D) →ₗ[Fq] LF L F' D' where
  toFun f := ⟨coordMap F F' c fun j => (f j : F), (hD _).2 fun j => (f j).2⟩
  map_add' f g := Subtype.ext (by
    simp only [Pi.add_apply, Submodule.coe_add]
    exact map_add (coordMap F F' c) (fun j => (f j : F)) fun j => (g j : F))
  map_smul' a f := Subtype.ext (by
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply]
    exact map_smul (coordMap F F' c) a fun j => (f j : F))

theorem IsConstExt.psi_bijective (h : IsConstExt Fq F L F' c) {D : Places.Divisor Fq F}
    {D' : Places.Divisor L F'}
    (hD : ∀ f : ι → F, coordMap F F' c f ∈ LF L F' D' ↔ ∀ j, f j ∈ LF Fq F D) :
    Function.Bijective (h.psi hD) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 : coordMap F F' c (fun j => (f j : F)) = 0 := congrArg Subtype.val hf
    rw [coordMap_apply] at h0
    funext j
    exact Subtype.ext (Fintype.linearIndependent_iff.1 h.linearIndependent _ h0 j)
  · intro y
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).1
      (h.span (Submodule.mem_top (x := (y : F'))))
    have hgy : coordMap F F' c g = y := hg
    have hmem := (hD g).1 (by rw [hgy]; exact y.2)
    exact ⟨fun j => ⟨g j, hmem j⟩, Subtype.ext hgy⟩

end ConstantFieldExtension

end RamanujanPetersson.RR


end

-- ===== S3.SB_GalA =====
section

/-!
# S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound

For a function field `E` over `Fq` that is Galois over `K = RatFunc Fq` with group `G`:
* `G` acts on `Rfin Fq E` (`galActRfin`), invariantly over `Fq[X]` (`isInvariant_poly`);
* an `L`-valued point `y` with `y ∘ g = Frob^m ∘ y` has a kernel `P` on which `g f ≡ f ^ (q ^ m)`
  (`valuation_twist_lt`), so twisted Stepanov bounds the number of such points
  (`card_twisted_le`): `N(g) ≤ ℓ0 (q ^ m + (2 g_E + 1) q ^ (m/2))`;
* if `ℓ0 ∣ m`, `N(g) = 0` unless `g` fixes the constant field (`fix_const_of_twist`).
-/

set_option autoImplicit false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- The kernel of a twisted Frobenius point satisfies the congruence of `valuation_twist_lt`. -/
theorem sub_mem_kerPlace (g : E ≃ₐ[RatFunc Fq] E) (Q : ℕ) (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ Q)
    (y : Places.Rfin Fq E →ₐ[Fq] L) (hy : twist y g = φ.comp y) (b : Places.Rfin Fq E) :
    g • b - b ^ Q ∈ (Places.kerPlace Fq L y).asIdeal := by
  change g • b - b ^ Q ∈ RingHom.ker y
  rw [RingHom.mem_ker, map_sub, map_pow]
  have := congrArg (fun z : Places.Rfin Fq E →ₐ[Fq] L => z b) hy
  simp only [twist_apply, AlgHom.comp_apply, hφ] at this
  rw [this, sub_self]

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_GalB =====
section

/-!
# S3-ZetaSB, E2b part B (generic half): Frobenius degree, lifting points, counting on `Fq[X]`

* `finrank_dvd_of_fixed` (B0): a finite field embedded in `L` with image fixed by `x ↦ x ^ (q ^ m)` has
  degree dividing `m`;
* `exists_algHom_comp_eq`, `exists_lift` (B2): `Fq`-points of `R` lift to `S` (integral, free of finite rank)
  when `m * (rank)! ∣ [L : Fq]`;
* `card_fixed_poly_ge` (B1): at least `q ^ m` points `Fq[X] → L` are fixed by `Frob^m`;
* group and constant-field facts used in the assembly.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.ZetaSB

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `Hom_Fq(S, L)` is finite for a Dedekind `S` with finite residue fields and an element of infinite order. -/
theorem finite_algHom_of_pow {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra Fq S]
    [Places.FiniteQuot S] [Infinite S] {t : S} (ht : ∀ N : ℕ, 2 ≤ N → t ^ N ≠ t)
    (L : Type*) [Field L] [Algebra Fq L] [Finite L] : Finite (S →ₐ[Fq] L) := by
  classical
  have : Module.Finite Fq L := Module.Finite.of_finite
  set T := (Places.finite_deg_dvd_of Fq ht (Module.finrank_pos (R := Fq) (M := L)).ne').toFinset
  have hmem : ∀ φ : S →ₐ[Fq] L, Places.kerPlace Fq L φ ∈ T := fun φ => by
    rw [Set.Finite.mem_toFinset]
    have := (Places.kerPlace Fq L φ).isMaximal
    letI : Field (S ⧸ (Places.kerPlace Fq L φ).asIdeal) := Ideal.Quotient.field _
    exact Places.finrank_dvd_of_algHom_field Fq (Places.fiberEquiv Fq L _ ⟨φ, rfl⟩)
  have hfib : ∀ P, {φ : S →ₐ[Fq] L | Places.kerPlace Fq L φ = P}.Finite := fun P => by
    have : Finite (S ⧸ P.asIdeal →ₐ[Fq] L) := Places.finite_algHom Fq
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (Places.fiberEquiv Fq L P).symm)
  exact Set.finite_univ_iff.mp ((T.finite_toSet.biUnion fun P _ => hfib P).subset fun φ _ =>
    Set.mem_biUnion (hmem φ) rfl)

/-- The kernel of a `Frob^m`-fixed point has degree dividing `m`. -/
theorem deg_kerPlace_dvd {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra Fq S]
    [Places.FiniteQuot S] [Infinite S] (L : Type*) [Field L] [Algebra Fq L] [Finite L] (m : ℕ)
    (w : S →ₐ[Fq] L) (hw : ∀ a, w a ^ (Fintype.card Fq ^ m) = w a) :
    Places.deg Fq (Places.kerPlace Fq L w) ∣ m := by
  have := (Places.kerPlace Fq L w).isMaximal
  letI : Field (S ⧸ (Places.kerPlace Fq L w).asIdeal) := Ideal.Quotient.field _
  refine finrank_dvd_of_fixed (Places.fiberEquiv Fq L _ ⟨w, rfl⟩) m fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hw a

end Generic

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_Upper =====
section

/-!
# S3-ZetaSB, D1: the Galois-twist upper bound

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`) and `F` with full constant field `Fq`:
* `exists_lift_tower` (U1): Frobenius-fixed points of `R` lift to `S` for a tower `R0 → R → S` with `S` free of
  finite rank over `R0`;
* `piInfR_mem`, `Cinf` (U2): every place over `x = ∞` contains `1/x`, so these places are finite in number;
  `Cinf` is the sum of their degrees;
* `numPoints_le_fixed_add` (U3): `N_m(F) ≤ #{w : Rfin F → L, Frob^m-fixed} + Cinf`;
* `card_Hs_eq` (U4): `|Gal(E/F)| = ℓ0 · |Gal(E/F) ⊓ ker constRes|`;
* `sum_twisted_H_eq` (U5): `Σ_{h ∈ Gal(E/F)} N(h) = |Gal(E/F)| · #{w fixed}`;
* `upper_bound_core` (U6): `N_m(F) ≤ q ^ m + (2 g_E + 1) q ^ (m/2) + Cinf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- (U5) `F`-side count, equality form: every Frobenius-fixed point of `Rfin F` lifts to `Rfin E`. -/
theorem sum_twisted_H_eq [IsGalois (RatFunc Fq) E] (ι : F →ₐ[RatFunc Fq] E)
    [Fintype (Places.Rfin Fq E →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq E →ₐ[Fq] L)]
    [Fintype (Places.Rfin Fq F →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq F →ₐ[Fq] L)]
    [Fintype (E ≃ₐ[RatFunc Fq] E)] [DecidablePred (· ∈ ι.fieldRange.fixingSubgroup)] (m : ℕ)
    (hL : m * (finrank Fq[X] (Places.Rfin Fq E)).factorial ∣ finrank Fq L)
    (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m)) :
    ∑ g ∈ Finset.univ.filter (· ∈ ι.fieldRange.fixingSubgroup),
      (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card =
    (Finset.univ.filter (· ∈ ι.fieldRange.fixingSubgroup)).card *
      (Finset.univ.filter fun w : Places.Rfin Fq F →ₐ[Fq] L => φ.comp w = w).card := by
  classical
  letI : Algebra (Places.Rfin Fq F) (Places.Rfin Fq E) := (finMap Fq ι).toRingHom.toAlgebra
  haveI : IsScalarTower Fq (Places.Rfin Fq F) (Places.Rfin Fq E) :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
      change algebraMap Fq E c = ι (algebraMap Fq F c)
      exact ((ι.restrictScalars Fq).commutes c).symm)
  haveI : IsScalarTower Fq[X] (Places.Rfin Fq F) (Places.Rfin Fq E) :=
    IsScalarTower.of_algebraMap_eq fun r => ((finMap Fq ι).commutes r).symm
  haveI : Algebra.IsIntegral (Places.Rfin Fq F) (Places.Rfin Fq E) :=
    ⟨fun b => (Algebra.IsIntegral.isIntegral (R := Fq[X]) b).tower_top⟩
  have hinj : Function.Injective (algebraMap (Places.Rfin Fq F) (Places.Rfin Fq E)) :=
    fun a b h => Subtype.ext ((ι : F →+* E).injective (congrArg Subtype.val h))
  haveI : SMulCommClass ι.fieldRange.fixingSubgroup (Places.Rfin Fq F) (Places.Rfin Fq E) :=
    ⟨fun h a b => Subtype.ext (by
      change (h : E ≃ₐ[RatFunc Fq] E) (ι a * b) = ι a * (h : E ≃ₐ[RatFunc Fq] E) b
      rw [map_mul, (IntermediateField.mem_fixingSubgroup_iff _ _).mp h.2 _ (ι.mem_fieldRange.mpr ⟨a, rfl⟩)])⟩
  haveI : Algebra.IsInvariant (Places.Rfin Fq F) (Places.Rfin Fq E) ι.fieldRange.fixingSubgroup := ⟨fun b hb => by
    have hfix : ∀ h ∈ ι.fieldRange.fixingSubgroup, h (b : E) = b := fun h hh => congrArg Subtype.val (hb ⟨h, hh⟩)
    have hmem : (b : E) ∈ ι.fieldRange := by
      rw [← IsGalois.fixedField_fixingSubgroup ι.fieldRange]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr hfix
    obtain ⟨a, ha⟩ := ι.mem_fieldRange.mp hmem
    have hint : IsIntegral Fq[X] a := by
      have hb2 : IsIntegral Fq[X] (b : E) := b.2
      rw [← ha] at hb2
      exact (isIntegral_algHom_iff (ι.restrictScalars Fq[X])
        (RingHom.injective (ι.restrictScalars Fq[X]).toRingHom)).mp hb2
    exact ⟨⟨a, hint⟩, Subtype.ext ha⟩⟩
  have hsum := sum_card_twisted_eq (G := ι.fieldRange.fixingSubgroup) (A := Places.Rfin Fq F)
    (B := Places.Rfin Fq E) φ
  have hconv : ∑ g ∈ Finset.univ.filter (· ∈ ι.fieldRange.fixingSubgroup),
      (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card =
      ∑ h : ι.fieldRange.fixingSubgroup,
        (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y h = φ.comp y).card :=
    Finset.sum_subtype _ (fun g => by simp) _
  rw [hconv, hsum]
  calc _ = ∑ z ∈ Finset.univ.filter (fun z : Places.Rfin Fq F →ₐ[Fq] L => φ.comp z = z),
        Fintype.card ι.fieldRange.fixingSubgroup := Finset.sum_congr rfl fun z hz => by
          rw [if_pos]
          rw [Finset.mem_filter] at hz
          have hz' : ∀ r, z r ^ (Fintype.card Fq ^ m) = z r := fun r => by
            rw [← hφ]
            exact congrArg (fun u : Places.Rfin Fq F →ₐ[Fq] L => u r) hz.2
          obtain ⟨y, hy⟩ := exists_lift_tower (R0 := Fq[X]) (R := Places.Rfin Fq F) (S := Places.Rfin Fq E)
            hinj m z hz' hL
          exact ⟨y, hy⟩
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm, Fintype.card_subtype]

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Zeta_B =====
section

/-!
# S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`

* `delta Fq F`: the least positive degree of a divisor; every divisor degree is a multiple of it, so
  `A_n = 0` unless `δ ∣ n` (`numEff_eq_zero_of_not_dvd`).
* `newton_delta`: the Newton identity compressed to multiples of `δ`.
* Divisor classes `Divisor ⧸ princ`. With full constant field (`constField Fq F = ⊥`), every class of degree
  `n ≥ 2g - 1` has `(q ^ (n + 1 - g) - 1) / (q - 1)` effective members and the number of such classes does not
  depend on `n ∈ δℕ`, whence `numEff_formula` : `(q - 1) A_n = h (q ^ (n + 1 - g) - 1)` and the linear recurrence
  `numEff_rec` : `A_{n+2δ} + q^δ A_n = (1 + q^δ) A_{n+δ}` for `δ ∣ n`, `n ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.ZetaSB

open Places RR

section Delta

end Delta

section Classes

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

theorem div_one' : (Places.div (1 : F) : Divisor Fq F) = 0 :=
  (Places.div_eq_zero_iff Fq F one_ne_zero).mpr (one_mem _)

variable {F} in
theorem div_algebraMap {c : Fq} (hc : c ≠ 0) : (Places.div (algebraMap Fq F c) : Divisor Fq F) = 0 :=
  (Places.div_eq_zero_iff Fq F ((_root_.map_ne_zero _).mpr hc)).mpr (IntermediateField.algebraMap_mem _ c)

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_EtCompact_PushBC =====
section

/-!
# S4-EtCompact (b2'): pushforward commutes with restriction to an etale chart

For an etale `c : V ⟶ X` and any `j : U ⟶ X`, put `U' = V ×_X U` with `j' = fst : U' ⟶ V`, `i = snd : U' ⟶ U`.
* `etBC`: `etComp c ⋙ etPull j ≅ etPull j' ⋙ etComp i` (`(W → V → X) ×_X U ≅ W ×_V U'` over `U`);
* **`pushResBC`**: `j_* ⋙ c^* ≅ i^* ⋙ j'_*` on etale sheaves (base change for an etale map);
* `stkBC` (`c` an open immersion): `(j_* G)_(c t) ≅ (j'_* (i^* G))_t`;
* **`stalkEquivBC`** (b2 on a chart): for `c : Spec A ⟶ X`, `j` open, `G` lisse, `t` closed,
  `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}`;
* on `P¹`: `p1Chart k s` (`chartA1` or `chartA1'`) and `p1Pt k s` with `p1Chart k s (p1Pt k s) = s` (closed if `s` is),
  `nonempty_pb` (`U ×_{P¹} A¹ ≠ ∅` for `U` nonempty), **`stalkEquivP1`**: `(j_* G)_s̄ ≃ (j'_* (i^* G))_η̄^{II}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PushBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Gen

end Gen

section Chart

open RamanujanPetersson.EtCompact.RelFull

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ] {X U : Scheme.{0}} (c : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion c]
  (j : U ⟶ X) [IsOpenImmersion j] [Nonempty (pullback c j : Scheme.{0})]

/-- **(b2) on a chart**: `(j_* G)_(c t) ≃ (j'_* (i^* G))_η̄^{II}` for `G` lisse on `U`. -/
def stalkEquivBC (G : EtSh Λ U) (hG : IsLisse Λ G) :
    stalk Λ ((push j Λ).obj G) (c t) ≃ₗ[Λ]
      invII A t ((push (pullback.fst c j) Λ).obj ((res (pullback.snd c j) Λ).obj G)) :=
  (stkBC c j Λ G t).toLinearEquiv.trans
    (stalkEquiv k A t ht (pullback.fst c j) ((res (pullback.snd c j) Λ).obj G) (isLisse_res _ hG))

end Chart

section P1

open RamanujanPetersson.EtCompact.RelFull

end P1

end RamanujanPetersson.EtCompact.PushBC

end

end

-- ===== S4.Def_RP_PicDescent_D3 =====
section

/-!
# S4-PicDescent, part D3: the ring pair `A → A' ≃ L ⊗ A`

Setting of D1 section `Rings` plus an algebra `A → A'` compatible with `F → F'`.
* `algebraMap_A_A'`: `algebraMap A A' = toA'`; `eAB : A ⊗[Fq] L ≃ₐ[A] A'`.
* `moduleFree`, `moduleFinite`, `finrank_A_A'` (`= [L : Fq]`), `formallyUnramified`, `isTorsionFree`.
* `galAct`: `Gal(L/Fq)` acts on `A'` by `galA'`; `smulCommClass`, `isInvariant` (fixed ring `A`),
  `exists_pullH_of_under_eq`: `Gal(L/Fq)` is transitive on the places of `A'` over a place of `A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Pointwise
open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section Pair

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)
  [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']

theorem galAct_smul (τ : L ≃ₐ[Fq] L) (y : A') :
    (galAct hli hsp hA hA' hc).smul τ y = galA' hli hsp hA hA' hc τ y := rfl

theorem smulCommClass : letI := galAct hli hsp hA hA' hc; SMulCommClass (L ≃ₐ[Fq] L) A A' := by
  letI := galAct hli hsp hA hA' hc
  refine ⟨fun τ a y => ?_⟩
  show galA' hli hsp hA hA' hc τ (a • y) = a • galA' hli hsp hA hA' hc τ y
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, galA'_algebraMap]

/-- **Transitivity on fibres**: places of `A'` over the same place of `A` are `Gal(L/Fq)`-conjugate. -/
theorem exists_pullH_of_under_eq [Finite L] [IsDedekindDomain A'] (w1 w2 : HeightOneSpectrum A')
    (h : w1.asIdeal.under A = w2.asIdeal.under A) :
    ∃ τ : L ≃ₐ[Fq] L, w2 = pullH (galA' hli hsp hA hA' hc τ) w1 := by
  letI := galAct hli hsp hA hA' hc
  haveI := smulCommClass hli hsp hA hA' hc
  haveI := isInvariant hli hsp hA hA' hc
  haveI := finite_gal (Fq := Fq) (L := L)
  haveI := w1.isPrime
  haveI := w2.isPrime
  obtain ⟨g, hg⟩ :=
    Algebra.IsInvariant.exists_smul_of_under_eq A A' (L ≃ₐ[Fq] L) w1.asIdeal w2.asIdeal h
  refine ⟨g⁻¹, HeightOneSpectrum.ext ?_⟩
  rw [pullH_asIdeal, hg, Ideal.pointwise_smul_eq_comap]
  ext y
  exact Iff.rfl

end Pair

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D4a =====
section

/-!
# S4-PicDescent, part D4a: places of a ring pair `A → A' ≃ L ⊗ A`, generic

Setting of D3 (Dedekind `A`, `A'`, finite `L`).
* `cont w = w ∩ A` (contraction); `ord_cont`: `ord_{cont w} f = ord_w f'`; fibres finite (`finite_cont`)
  and nonempty (`exists_cont_eq`); `deg_cont_mul`: `deg (cont w) · f(w) = [L : Fq] · deg_L w`;
  `sum_deg_cont`: `Σ_{cont w = v} deg_L w = deg v`.
* Galois: `cont_pullH`, `ord_pullH` (`ord_{τ⁻¹ w} f = ord_w (gal τ f)`), `pullH_pullH`, `pullH_one`,
  `plEquiv`, `exists_pullH_of_cont_eq` (transitivity on fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain

namespace RamanujanPetersson.PicDescent

section PairPlaces

variable {Fq : Type*} [Field Fq] {L : Type*} [Field L] [Algebra Fq L]
  {F : Type*} [Field F] [Algebra Fq F] {F' : Type*} [Field F'] [Algebra L F'] [Algebra F F']
  [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
  {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
  (hli : LinearIndependent F fun j => algebraMap L F' (c j))
  (hsp : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L F' (c j)))
  {A : Type*} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  {A' : Type*} [CommRing A'] [Algebra L A'] [Algebra A' F'] [IsScalarTower L A' F']
  (hA : Function.Injective (algebraMap A F)) (hA' : Function.Injective (algebraMap A' F'))
  (hc : ∀ f : ι → F, (∑ j, f j • algebraMap L F' (c j)) ∈ (algebraMap A' F').range ↔
    ∀ j, f j ∈ (algebraMap A F).range)
  [Algebra A A'] [Algebra A F'] [IsScalarTower A F F'] [IsScalarTower A A' F']
  [IsDedekindDomain A] [IsDedekindDomain A'] [Finite L]

theorem cont_asIdeal (w : HeightOneSpectrum A') :
    (cont hli hsp hA hA' hc w).asIdeal = w.asIdeal.comap (algebraMap A A') := rfl

theorem cont_pullH (τ : L ≃ₐ[Fq] L) (w : HeightOneSpectrum A') :
    cont hli hsp hA hA' hc (pullH (galA' hli hsp hA hA' hc τ) w) = cont hli hsp hA hA' hc w := by
  apply HeightOneSpectrum.ext
  ext a
  show galA' hli hsp hA hA' hc τ (algebraMap A A' a) ∈ w.asIdeal ↔ algebraMap A A' a ∈ w.asIdeal
  rw [galA'_algebraMap]

/-- `w ↦ τ⁻¹ w` as a bijection of places. -/
noncomputable def plEquiv (τ : L ≃ₐ[Fq] L) : HeightOneSpectrum A' ≃ HeightOneSpectrum A' where
  toFun := pullH (galA' hli hsp hA hA' hc τ)
  invFun := pullH (galA' hli hsp hA hA' hc τ⁻¹)
  left_inv w := by
    show pullH _ (pullH _ w) = w
    rw [pullH_pullH, mul_inv_cancel, pullH_one]
  right_inv w := by
    show pullH _ (pullH _ w) = w
    rw [pullH_pullH, inv_mul_cancel, pullH_one]

/-- **Transitivity**: places with the same contraction are `Gal(L/Fq)`-conjugate. -/
theorem exists_pullH_of_cont_eq (w1 w2 : HeightOneSpectrum A')
    (h : cont hli hsp hA hA' hc w1 = cont hli hsp hA hA' hc w2) :
    ∃ τ : L ≃ₐ[Fq] L, w2 = pullH (galA' hli hsp hA hA' hc τ) w1 :=
  exists_pullH_of_under_eq hli hsp hA hA' hc w1 w2 (congrArg HeightOneSpectrum.asIdeal h)

end PairPlaces

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_D4b =====
section

/-!
# S4-PicDescent, part D4b: contraction of places for a constant field extension

For `h : RR.IsConstExt Fq F L F' c`: the ring pairs `Rfin(F) → Rfin(F')`, `Rinf(F) → Rinf(F')` (`algFin`, `algInf`,
towers), `contract : Place L F' → Place Fq F`, `ord_contract` (orders agree), the finite fibres `fibre h P`
(`mem_fibre`), `sum_deg_fibre` (`Σ_{P' | P} deg_L P' = deg P`), `exists_contract_eq`,
the Galois action on places `plE h τ` with `contract_plE`, `ord_plE`, `exists_plE_of_contract_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places

section ConstPlaces

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {L : Type*} [Field L] [Fintype L] [Algebra Fq L] [DecidableEq (RatFunc L)]
variable {F' : Type*} [Field F'] [Algebra L F'] [Algebra L[X] F'] [Algebra (RatFunc L) F']
  [IsScalarTower L[X] (RatFunc L) F'] [IsScalarTower L L[X] F'] [FunctionField L F']
  [Algebra.IsSeparable (RatFunc L) F']
variable [Algebra F F'] [Algebra Fq F'] [IsScalarTower Fq F F'] [IsScalarTower Fq L F']
variable {ι : Type*} [Fintype ι] {c : Module.Basis ι Fq L}
variable (h : RR.IsConstExt Fq F L F' c)

/-- Contraction of finite places. -/
noncomputable def contFin (w : HeightOneSpectrum (Rfin L F')) : HeightOneSpectrum (Rfin Fq F) :=
  letI := algFin h; haveI := towerFin h
  cont h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin w

/-- Contraction of places over `∞`. -/
noncomputable def contInf (w : HeightOneSpectrum (Rinf L F')) : HeightOneSpectrum (Rinf Fq F) :=
  letI := algInf h; haveI := towerInf h
  cont h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf w

theorem finite_contFin (v : HeightOneSpectrum (Rfin Fq F)) : {w | contFin h w = v}.Finite := by
  letI := algFin h; haveI := towerFin h
  exact finite_cont h.linearIndependent h.span (injFin Fq F) (injFin L F') h.fin v

theorem finite_contInf (v : HeightOneSpectrum (Rinf Fq F)) : {w | contInf h w = v}.Finite := by
  letI := algInf h; haveI := towerInf h
  exact finite_cont h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf v

end ConstPlaces

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CP4a_Bdry =====
section

/-!
# S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)

* `trueTau D ψ`, `trueH D ψ`, `trueTau_spec` (`ψ⁻¹ • P s = h_s • P (τ s)`), `trueCompat`: the boundary permutation of
  `ψ` WITH its defining property (`BdryData.frobTau` is a bare choice without it).
* `sres D s := bres (P s)`: injective (`sres_injective`); `sres (τ s) = (sres s)^q` for `ψ = φ⁻¹` (`sres_trueTau`).
* `iterate_trueTau_eq_iff`: `τ^m s = s ↔ sres s` has values in `𝔽_{q^m}`.
* `levelField k0 M m` (`x^{q^m} = x`), `card_levelField`, `finrank_levelField` (`= m`).
* `card_fix_eq`: `#{s | τ^m s = s} = #Hom_{k0}(R0, 𝔽_{q^m})`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section True

end True

section Level

end Level

section Sres

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
  {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e)
  (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
  (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
    Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)
  {q : ℕ} {S : Type} (D : BdryData A K q R0 S) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q)

include he hζ hgood hDB in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`#{s | τ^m s = s} = #Hom_{k0}(R0, 𝔽_{q^m})`** for the true boundary permutation of `φ⁻¹`. -/
theorem card_fix_eq (hq : q = p ^ e) {φ : Pi1 A K} (hφ : IsFrobLift A K q φ) {k0 : Type} [Field k0]
    [Fintype k0] [Algebra k0 R0] [Algebra k0 (maxUnram A K)] (hq0 : Fintype.card k0 = q)
    (hcomp : ∀ a : k0, algebraMap k0 (maxUnram A K) a = algebraMap R0 (maxUnram A K) (algebraMap k0 R0 a))
    (r0 : R0) (hr0 : ∀ N : ℕ, 2 ≤ N → r0 ^ N ≠ r0) [Fintype S] [DecidableEq S] (m : ℕ) (hm : 0 < m) :
    (Finset.univ.filter fun s => (trueTau D φ⁻¹)^[m] s = s).card =
      Nat.card (R0 →ₐ[k0] levelField k0 (maxUnram A K) m) := by
  have hmem : ∀ s, (trueTau D φ⁻¹)^[m] s = s → ∀ r,
      sres he hζ hgood D hDB s r ∈ levelField k0 (maxUnram A K) m := fun s hs r =>
    mem_levelField.2 (by rw [hq0]; exact (iterate_trueTau_eq_iff he hζ hgood D hDB hq hφ m s).1 hs r)
  have hconstR : ∀ a : k0, IsConst (p ^ e) (algebraMap R0 (maxUnram A K) (algebraMap k0 R0 a)) := by
    intro a
    rw [← hcomp]
    exact ⟨1, one_pos, by rw [pow_one, ← hq, ← hq0, ← map_pow, FiniteField.pow_card]⟩
  have hconst : ∀ s a, sres he hζ hgood D hDB s (algebraMap k0 R0 a) = algebraMap k0 (maxUnram A K) a := by
    intro s a
    show bres he hζ hgood (D.P s) ((hDB _).1 (D.mem s)) (algebraMap k0 R0 a) = _
    rw [bres_const he hζ hgood (D.P s) ((hDB _).1 (D.mem s)) (hconstR a), hcomp]
  let Φ : {s // (trueTau D φ⁻¹)^[m] s = s} → (R0 →ₐ[k0] levelField k0 (maxUnram A K) m) :=
    fun s => toLevelHom (sres he hζ hgood D hDB s.1) (hmem s.1 s.2) (hconst s.1)
  have hinj : Function.Injective Φ := by
    intro s t hst
    apply Subtype.ext
    apply sres_injective he hζ hgood D hDB hq
    apply RingHom.ext
    intro r
    exact congrArg (fun f : R0 →ₐ[k0] levelField k0 (maxUnram A K) m =>
      ((f r : levelField k0 (maxUnram A K) m) : maxUnram A K)) hst
  have hsurj : Function.Surjective Φ := by
    intro ψ
    let χ : R0 →+* maxUnram A K := ((levelField k0 (maxUnram A K) m).val.comp ψ).toRingHom
    have hχ : ∀ a : k0, χ (algebraMap k0 R0 a) = algebraMap R0 (maxUnram A K) (algebraMap k0 R0 a) := by
      intro a
      rw [← hcomp]
      exact ((levelField k0 (maxUnram A K) m).val.comp ψ).commutes a
    have hχmem : ∀ r, χ r ∈ levelField k0 (maxUnram A K) m := fun r => (ψ r).2
    have hker : RingHom.ker χ ≠ ⊥ := by
      intro h0
      have hinjχ : Function.Injective χ := (RingHom.injective_iff_ker_eq_bot χ).2 h0
      have h1q : 1 < q := by rw [← hq0]; exact Fintype.one_lt_card
      have hq1 : 2 ≤ q ^ m :=
        calc 2 ≤ q := h1q
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
      apply hr0 (q ^ m) hq1
      apply hinjχ
      rw [map_pow]
      have h := mem_levelField.1 (hχmem r0)
      rwa [hq0] at h
    have hφ' : IsFrobLift A K (p ^ e) φ := by rw [← hq]; exact hφ
    obtain ⟨Q, hQ, hQχ⟩ := exists_bres_eq he hζ hgood hφ' (hq0.trans hq) χ hχ hker
    obtain ⟨s, g, hg, hQs⟩ := D.cover Q ((hDB Q).2 hQ)
    have hg' : g ∈ pi1geo A K (p ^ e) := by rw [← hq]; exact hg
    have hs := (hDB _).1 (D.mem s)
    have hsχ : sres he hζ hgood D hDB s = χ :=
      ((bres_geo he hζ hgood hg' (D.P s) hs).symm.trans
        (bres_congr he hζ hgood hQs hQ (isBdryPrime_smul A K R0 g hs)).symm).trans hQχ
    have hfix : (trueTau D φ⁻¹)^[m] s = s := by
      rw [iterate_trueTau_eq_iff he hζ hgood D hDB hq hφ m s]
      intro r
      rw [hsχ, ← hq0]
      exact mem_levelField.1 (hχmem r)
    refine ⟨⟨s, hfix⟩, ?_⟩
    apply AlgHom.ext
    intro r
    apply Subtype.ext
    show sres he hζ hgood D hDB s r = ((ψ r : levelField k0 (maxUnram A K) m) : maxUnram A K)
    exact (RingHom.congr_fun hsχ r).trans rfl
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩)

end Sres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_Kummer_PicMap =====
section

/-!
# S4-Kummer K5d (part B): `H¹_par(π₁^geo, Z/N) ≃ Pic⁰(X̄)[N]`

Session 10 (compiled). `Psi hk N α = [div(α ^ N) / N]`; parabolic radicals have `N ∣ ord` everywhere
(`dvd_ord_of_par`: finite places by Lev, infinite places by InfMain); `Psi_mul`, `Psi_congr` (depends only on the class),
`Psi_mem`, `mem_fixUnits_of_Psi_eq_zero` (kernel), `exists_Psi_eq` (surjective), `exists_kummerPicEquiv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh IsDedekindDomain Polynomial PicDescent Places

noncomputable section

section Generic

end Generic

section Curve

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable (hk : constField Fq F = ⊥)

section PsiMap

variable {p e : ℕ} [Fact p.Prime] [CharP F p]

variable (hq : Fintype.card Fq = p ^ e) (he : 0 < e) {N : ℕ} [NeZero N] (hNf : IsUnit (N : Rfin Fq F)) (hNi : IsUnit (N : Rinf Fq F)) {ζ : maxUnram (Rfin Fq F) F} (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ pi1geo (Rfin Fq F) F (Fintype.card Fq), σ ζ = ζ) {S : Type} (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q) (hlift : BdryLift (Rfin Fq F) F (Rinf Fq F))

include hk hq he hNf hNi hDB hlift

/-- A parabolic radical: `N ∣ ord_P (α ^ N)` at every place `P` of a constant level containing `α ^ N`. -/
theorem dvd_ord_of_par (m : ℕ) [NeZero m] {a : Fc Fq F (AlgebraicClosure F) m} (ha : a ≠ 0)
    {α : (maxUnram (Rfin Fq F) F)ˣ} (hα : α ∈ rad (pi1geo (Rfin Fq F) F (Fintype.card Fq)) N)
    (haα : ((α : maxUnram (Rfin Fq F) F) : AlgebraicClosure F) ^ N = a)
    (hpar : kclass hζ hζΓ hα ∈ curveH1par (Fintype.card Fq) (triv F (maxUnram (Rfin Fq F) F) N) D) :
    ∀ P : Place (Lc Fq (AlgebraicClosure F) m) (Fc Fq F (AlgebraicClosure F) m), (N : ℤ) ∣ P.ord a := by
  rintro (v | v)
  · exact (forall_dvd_ord_iff hk hq he m hNf ha).2
      (fun γ hγ => mem_maxUnram_of_pow_eq hζ α (hγ.trans haα.symm)) v
  · exact ((kclass_mem_curveH1par_iff_ord hk hq he m hNi hζ hζΓ D hDB hlift ha hα haα).2.1 hpar) v

end PsiMap

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_CP4a_BdryInf =====
section

/-!
# S4-CP4a, part e3c: the boundary count over `∞` and Lefschetz with `#U(𝔽_{q^m})`

For the chart `Rinf` at infinity of a function field `F/𝔽_q`, with `𝔽_{q^m} ⊆ K_U` for all `m` (`hζc`):
* `good_inf`: residue rings of boundary primes are finite of `q`-power order.
* `card_fix_inf`: `#{s | τ^m s = s} = #Hom_{𝔽_q}(Rinf, 𝔽_{q^m})` for the true boundary permutation `τ` of `φ⁻¹`.
* `numPoints_eq_add_fix`: `N_m = #U(𝔽_{q^m}) + #{s | τ^m s = s}`, `#U(L) := #Hom_{𝔽_q}(Rfin, L)`, `[L : 𝔽_q] = m`.
* `lefschetz_count`: `Tr(F^m | H²_c) - Tr(F^m | H¹_c) = #U(𝔽_{q^m})` in `ℤ/l^n` (Core B as a hypothesis).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open Places ZetaSB PicDescent RR CoreA CurveCoh Kummer GalCover

noncomputable section

section BdryInf

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable {N : ℕ} [NeZero N] {S : Type} (D : BdryData (Rfin Fq F) F (Fintype.card Fq) (Rinf Fq F) S) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime (Rfin Fq F) F (Rinf Fq F) Q)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc hDB in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Fixed boundary points over `∞`**: `#{s | τ^m s = s} = #Hom_{𝔽_q}(Rinf, 𝔽_{q^m})`. -/
theorem card_fix_inf {φ : Pi1 (Rfin Fq F) F} (hφ : IsFrobLift (Rfin Fq F) F (Fintype.card Fq) φ)
    [Fintype S] [DecidableEq S] (m : ℕ) (hm : 0 < m) :
    (Finset.univ.filter fun s => (trueTau D φ⁻¹)^[m] s = s).card =
      Nat.card (Rinf Fq F →ₐ[Fq] levelField Fq (maxUnram (Rfin Fq F) F) m) :=
  card_fix_eq he hζc (good_inf hq) D hDB hq hφ rfl algebraMap_Fq_maxUnram
    (algebraMap (Oinf Fq) (Rinf Fq F) (piInf Fq)) (fun _ hN => piInf_pow_ne_self Fq F hN) m hm

end BdryInf

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacRRFam_E =====
section

/-!
# Places over an arbitrary field, part E: function fields over `K` and the product formula

For a function field `F / K(x)` over an arbitrary field `K`: the rings `Rfin`, `Rinf` of S3-Places have
finite-dimensional quotients (`FDQ`), `dim_K Rfin/(a) = deg_x N(a)`, `dim_K Rinf/(c) = -deg_x N(c)`
(Smith normal form over the PIDs `K[X]` and `Oinf K`), hence the product formula
`degS_fin_add_degS_inf` with no finiteness assumption on `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf)

section Smith

end Smith

section FunctionFieldSetup

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable {K F}

/-- The product formula, split into the finite and the infinite places. -/
theorem degS_fin_add_degS_inf {f : F} (hf : f ≠ 0) :
    degS K (divS (Rfin K F) f) + degS K (divS (Rinf K F) f) = 0 := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (Rfin K F) f
  obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective (Rinf K F) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hf hab.symm
  have hc0 : c ≠ 0 := by rintro rfl; simp at hcd; exact hf hcd.symm
  have inj1 := IsFractionRing.injective (Rfin K F) F
  have inj2 := IsFractionRing.injective (Rinf K F) F
  have ha' : algebraMap (Rfin K F) F a ≠ 0 := (map_ne_zero_iff _ inj1).mpr ha0
  have hb' : algebraMap (Rfin K F) F b ≠ 0 := (map_ne_zero_iff _ inj1).mpr hb0
  have hc' : algebraMap (Rinf K F) F c ≠ 0 := (map_ne_zero_iff _ inj2).mpr hc0
  have hd' : algebraMap (Rinf K F) F d ≠ 0 := (map_ne_zero_iff _ inj2).mpr hd0
  have e1 : Algebra.norm (RatFunc K) f * Algebra.norm (RatFunc K) (algebraMap (Rfin K F) F b) =
      Algebra.norm (RatFunc K) (algebraMap (Rfin K F) F a) := by
    rw [← map_mul, ← hab, div_mul_cancel₀ _ hb']
  have e2 : Algebra.norm (RatFunc K) f * Algebra.norm (RatFunc K) (algebraMap (Rinf K F) F d) =
      Algebra.norm (RatFunc K) (algebraMap (Rinf K F) F c) := by
    rw [← map_mul, ← hcd, div_mul_cancel₀ _ hd']
  have nf : Algebra.norm (RatFunc K) f ≠ 0 := Algebra.norm_ne_zero_iff.mpr hf
  have nb : Algebra.norm (RatFunc K) (algebraMap (Rfin K F) F b) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb'
  have nd : Algebra.norm (RatFunc K) (algebraMap (Rinf K F) F d) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hd'
  have i1 := congrArg RatFunc.intDegree e1
  have i2 := congrArg RatFunc.intDegree e2
  rw [RatFunc.intDegree_mul nf nb] at i1
  rw [RatFunc.intDegree_mul nf nd] at i2
  have p1 : degS K (divS (Rfin K F) f) =
      (Algebra.norm (RatFunc K) (algebraMap (Rfin K F) F a)).intDegree -
        (Algebra.norm (RatFunc K) (algebraMap (Rfin K F) F b)).intDegree := by
    rw [← hab, divS_div ha' hb', degS_sub, degS_fin ha0, degS_fin hb0]
  have p2 : degS K (divS (Rinf K F) f) =
      -(Algebra.norm (RatFunc K) (algebraMap (Rinf K F) F c)).intDegree +
        (Algebra.norm (RatFunc K) (algebraMap (Rinf K F) F d)).intDegree := by
    rw [← hcd, divS_div hc' hd', degS_sub, degS_inf hc0, degS_inf hd0]; ring
  rw [p1, p2]
  omega

end FunctionFieldSetup

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacRRFam_F =====
section

/-!
# Places over an arbitrary field, part F: divisors, the product formula, the constant field

Fintype-free copies of S3-Places for a function field `F / K(x)` over an arbitrary field `K`
(reusing the S3 definitions `Place`, `Divisor`, `Place.deg`, `Place.ord`, `Divisor.deg`, `constField`):
`div`, `deg_div` (product formula), `finrank_constField_dvd`, `finiteDimensional_constField`,
`mem_constField_of_ord_nonneg` (no poles ⇒ constant), `ord_eq_zero_of_mem_constField`, `div_eq_zero_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.Places (Oinf piInf ord cnt deg degS mem_Oinf_iff' Rfin Rinf Place Divisor constField valuation_le_one_of_neg_log_nonneg neg_log_nonneg_of_valuation_le_one neg_log_nonneg_algebraMap min_neg_log_le_neg_log_add)

section Divisors

end Divisors

section ConstantField

end ConstantField

section NoPoles

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]
variable (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem isIntegral_poly_of_ord_nonneg {f : F}
    (h : ∀ P : HeightOneSpectrum (Rfin K F), 0 ≤ ord P f) : IsIntegral K[X] f := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (K := F) f
    (fun P => valuation_le_one_of_neg_log_nonneg P (h P))
  exact a.2

theorem isIntegral_Oinf_of_ord_nonneg {f : F}
    (h : ∀ P : HeightOneSpectrum (Rinf K F), 0 ≤ ord P f) : IsIntegral (Oinf K) f := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (K := F) f
    (fun P => valuation_le_one_of_neg_log_nonneg P (h P))
  exact a.2

/-- A polynomial in `x` that is regular at `x = ∞` is a constant. -/
theorem mem_range_of_mem_Oinf {p : K[X]} (h : algebraMap K[X] (RatFunc K) p ∈ Oinf K) :
    algebraMap K[X] (RatFunc K) p ∈ Set.range (algebraMap K (RatFunc K)) := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  have hne : algebraMap K[X] (RatFunc K) p ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
  have h2 := (mem_Oinf_iff' K hne).mp h
  rw [RatFunc.intDegree_polynomial] at h2
  have hdeg : p.natDegree = 0 := by omega
  refine ⟨p.coeff 0, ?_⟩
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq,
    ← eq_C_of_natDegree_eq_zero hdeg]

/-- Integral over `K[x]` and over the valuation ring at `∞` implies integral over `K`. -/
theorem isIntegral_of_isIntegral_poly_Oinf {f : F} (h1 : IsIntegral K[X] f)
    (h2 : IsIntegral (Oinf K) f) : IsIntegral K f := by
  have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) h1
  have e2 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) h2
  have hl : minpoly (RatFunc K) f ∈ lifts (algebraMap K (RatFunc K)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hc2 : (minpoly (RatFunc K) f).coeff n ∈ Oinf K := by
      rw [e2, coeff_map]
      exact SetLike.coe_mem _
    rw [e1, coeff_map] at hc2 ⊢
    exact mem_range_of_mem_Oinf K hc2
  obtain ⟨q, hq, -, hmon⟩ := lifts_and_degree_eq_and_monic hl (minpoly.monic h1.tower_top)
  refine ⟨q, hmon, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap (RatFunc K), hq, minpoly.aeval]

/-- Nonzero constants have neither zeros nor poles. -/
theorem ord_eq_zero_of_mem_constField {f : F} (hf : f ∈ constField K F) (hf0 : f ≠ 0)
    (P : Place K F) : P.ord f = 0 := by
  have h1 := ord_nonneg_of_mem_constField K F hf P
  have h2 := ord_nonneg_of_mem_constField K F (inv_mem hf) P
  have h3 : P.ord (f * f⁻¹) = P.ord f + P.ord f⁻¹ := Place.ord_mul P hf0 (inv_ne_zero hf0)
  rw [mul_inv_cancel₀ hf0, Place.ord_one] at h3
  omega

end NoPoles

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacComplete_PlaceF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)

* `placeVal P : Valuation F ℤᵐ⁰` (the valuation of a place), `ord_eq_neg_log`;
* `placeVal_algebraMap` (trivial on `K^×`), `exists_placeVal_unif` (normalized);
* `placeVal_inl_x_le` / `one_lt_placeVal_inr_x`: finite places see `x` as integral, infinite ones as a pole;
* **`placeVal_injective`** and **`exists_placeVal_eq`**: the places of `F` are exactly the normalized discrete
  valuations of `F` trivial on `K^×` (independent of the coordinate `x`);
* **`placeEquiv σ`** for `σ : F ≃ₐ[K] F'` (two function-field structures): a bijection of places with
  `ord_placeEquiv : (placeEquiv σ P).ord (σ f) = P.ord f`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Oinf piInf Rfin Rinf Place span_piInf_isMaximal mem_Oinf_iff')

section PlaceF

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

section Range

variable (w : Valuation F ℤᵐ⁰) (hK : ∀ c : K, c ≠ 0 → w (algebraMap K F c) = 1)
include hK

theorem val_Oinf_le_one (hx : 1 < w (algebraMap K[X] F X)) (s : Oinf K) :
    w (algebraMap (Oinf K) F s) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply (Oinf K) (RatFunc K) F]
  set f : RatFunc K := algebraMap (Oinf K) (RatFunc K) s with hfdef
  by_cases hf : f = 0
  · rw [hf, map_zero, map_zero]; exact zero_le'
  have hdeg := (mem_Oinf_iff' K hf).1 s.2
  unfold RatFunc.intDegree at hdeg
  rw [← RatFunc.num_div_denom f, map_div₀, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) F,
    ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) F, map_div₀, algebraMap_eq_aeval f.num,
    algebraMap_eq_aeval f.denom, val_aeval_of_one_lt w hK hx (RatFunc.num_ne_zero hf),
    val_aeval_of_one_lt w hK hx f.denom_ne_zero]
  exact div_le_one_of_le₀ (pow_le_pow_right₀ hx.le (by omega)) zero_le'

/-- **Every normalized discrete valuation of `F` trivial on `K^×` is a place.** -/
theorem exists_placeVal_eq {ϖ : F} (hϖ : w ϖ = WithZero.exp (-1 : ℤ)) :
    ∃ P : Place K F, placeVal P = w := by
  by_cases hx : w (algebraMap K[X] F X) ≤ 1
  · have hS : ∀ p : K[X], w (algebraMap K[X] F p) ≤ 1 := fun p => by
      rw [algebraMap_eq_aeval]; exact val_aeval_le_one w hK hx p
    obtain ⟨P, hP⟩ := exists_heightOneSpectrum_valuation_eq (R := Rfin K F) w hϖ
      (fun r => by
        have hr : IsIntegral K[X] (r : F) := by
          first
            | exact r.2
            | exact mem_integralClosure_iff.1 r.2
        exact val_le_one_of_isIntegral w hS hr)
    exact ⟨Sum.inl P, hP⟩
  · rw [not_le] at hx
    obtain ⟨Q, hQ⟩ := exists_heightOneSpectrum_valuation_eq (R := Rinf K F) w hϖ
      (fun r => by
        have hr : IsIntegral (Oinf K) (r : F) := by
          first
            | exact r.2
            | exact mem_integralClosure_iff.1 r.2
        exact val_le_one_of_isIntegral w (val_Oinf_le_one w hK hx) hr)
    exact ⟨Sum.inr Q, hQ⟩

end Range

section Equiv

end Equiv

end PlaceF

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_GenF =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `GenF` (the synonym with coordinate `h`)

* `ratHom K hh : K(X) →ₐ[K] F`, `X ↦ h` (`h` transcendental), `ratEquiv K hh : K(X) ≃+* K⟮h⟯`;
* bridge for the package coordinate `x`: `FiniteDimensional K⟮x⟯ F`, `Algebra.IsSeparable K⟮x⟯ F`;
* `GenF K F h`: a type synonym of `F` with the function-field package whose coordinate is `h`
  (`genAlg_apply`, `genAlg_X`, `FunctionField`, separability from `Algebra.IsSeparable K⟮h⟯ F`);
* `genEquiv`, `genPlace` (places of `F` and of `GenF K F h`, preserving `ord`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place)

section RatHom

end RatHom

section Bridge

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem ratHom_xF : (ratHom K (transcendental_xF K F)).toRingHom = algebraMap (RatFunc K) F := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors K[X]) (RingHom.ext fun p => ?_)
  show ratHom K (transcendental_xF K F) (algebraMap K[X] (RatFunc K) p) =
    algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p)
  rw [ratHom_algebraMap, ← IsScalarTower.algebraMap_apply]
  exact (algebraMap_eq_aeval p).symm

end Bridge

section Gen

end Gen

section GenPlace

end GenPlace

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_SecB =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)

* `card_of_cnt_le_one`: converse of `div_of_card`: if all zeros of `s` are simple, `#Z = deg Hn`.
* `exactPoleH_of_nonpos`: no zeros at infinity gives `ExactPoleH s (poleDiv s)`.
* `ord_inr_prod`: `q(x) = ∏_{c ∈ Λ} (x - c)` has a pole of order `≥ #Λ` at every infinite place.
* `secOf g Λ := g · q_Λ(x)`; **`exists_secOf`**: for `g ≠ 0` with simple zeros, for all large generic `Λ`,
  `secOf g Λ` has exact poles, only simple zeros, and zero set `Z(g) ∪ {x ∈ Λ}`.
* **`exists_secP`**: through every closed point there is such a family of sections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecB

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

theorem ord_inr_prod (Q : HeightOneSpectrum (Rinf K F)) (Λ : Finset K) :
    Places.ord Q (incB K F (algebraMap K[X] (Rfin K F) (∏ c ∈ Λ, (X - C c)))) ≤ -(Λ.card : ℤ) := by
  rw [incB_prod]
  exact ord_inr_prodF Q Λ

end SecB

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacChunkB_Mul =====
section

/-!
# Group chunk B3 (unit S4-JacChunkB): the multiplication `μ : G ×_k G ⟶ G`

* `G` is geometrically reduced over `k` (its charts are copies of `X`);
* `Rt τ`: a chosen right translation by `τ ∈ H`;
* `mu`: glued over the charts `G ×_k X ⟶ G ×_k G`, `(g, x) ↦ (g, ι τ x)`, from `(g, x) ↦ act (R_τ g, x)`;
  `PtT (mu t) = PtT (pr₁ t) * PtT (pr₂ t)` at closed points.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- `(g, x) ↦ (R_τ g, x)`. -/
noncomputable def mapR (τ : C.H) : pullback (sG C.H) (X ↘ Spec (.of k)) ⟶ pullback (sG C.H) (X ↘ Spec (.of k)) :=
  pullback.map _ _ _ _ (C.Rt τ) (𝟙 X) (𝟙 _) (by rw [Category.comp_id, C.Rt_over])
    (by rw [Category.comp_id, Category.id_comp])

@[reassoc]
lemma mapR_fst (τ : C.H) : C.mapR τ ≫ pullback.fst (sG C.H) (X ↘ Spec (.of k)) =
    pullback.fst (sG C.H) (X ↘ Spec (.of k)) ≫ C.Rt τ := pullback.lift_fst _ _ _

@[reassoc]
lemma mapR_snd (τ : C.H) : C.mapR τ ≫ pullback.snd (sG C.H) (X ↘ Spec (.of k)) =
    pullback.snd (sG C.H) (X ↘ Spec (.of k)) := (pullback.lift_snd _ _ _).trans (Category.comp_id _)

lemma mapR_sGX (τ : C.H) : C.mapR τ ≫ C.sGX = C.sGX := by
  show C.mapR τ ≫ pullback.fst (sG C.H) (X ↘ Spec (.of k)) ≫ sG C.H = pullback.fst _ _ ≫ sG C.H
  rw [C.mapR_fst_assoc, C.Rt_over]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacChunkB_Inv =====
section

/-!
# Group chunk B3, part 2 (unit S4-JacChunkB): the inverse `G ⟶ G` and the unit point

* `Uv v`: the open `{x | (v, x) ∈ range Ψ}` of `X`; on it `sv v := trS (secL v) Ψ` picks `z ∈ Ω` with
  `m z = v`, `pr₂ z = x`, so `λ_{pr₁ z} = λ_v λ_x⁻¹`;
* `ginv`: glued over the charts `ι σ` restricted to `Uv v`, from `x ↦ R_{σ⁻¹} (ι λ_v⁻¹ (pr₁ z))`;
  `PtT (ginv g) = (PtT g)⁻¹` at closed points;
* `ptH h`: the closed point of `G` named by `h ∈ H`; `eta`: the `k`-point at `ptH 1`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacChunk

open CategoryTheory Limits AlgebraicGeometry Topology

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsReduced X]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [X.IsSeparated]
  [IrreducibleSpace X] [GeometricallyReduced (X ↘ Spec (.of k))]

namespace StrictChunk

variable (C : StrictChunk (X ↘ Spec (.of k)))

/-- `x ↦ R_{σ⁻¹} (ι λ_v⁻¹ (pr₁ (sv v x)))`, of value `λ_x⁻¹ σ⁻¹`. -/
noncomputable def invφ (i : C.H × {v : X // IsClosed ({v} : Set X)}) : C.invP i ⟶ G C.H :=
  C.sv i.2.1 i.2.2 ≫ C.Ω.ι ≫ pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) ≫
    ι C.H ⟨(C.lamB i.2.1 i.2.2)⁻¹, inv_mem (C.lamB_mem_H _ _)⟩ ≫ C.Rt i.1⁻¹

lemma ginv_over (i : C.H × {v : X // IsClosed ({v} : Set X)}) :
    C.invφ i ≫ sG C.H = C.invj i ≫ sG C.H := by
  simp only [invφ, invj, Category.assoc, C.Rt_over, ι_sG]
  exact C.sv_over i.2.1 i.2.2

/-- The value of a chart of the inverse: `PtT (invφ i p) = (PtT (invj i p))⁻¹`. -/
lemma ginv_val (i : C.H × {v : X // IsClosed ({v} : Set X)}) (p : C.invP i) (hp : IsClosed {p}) :
    IsClosed {C.invφ i p} ∧ C.PtT (C.invφ i p) = (C.PtT (C.invj i p))⁻¹ := by
  obtain ⟨σ, v, hv⟩ := i
  have hq : IsClosed {p.1} := isClosed_val (k := k) _ p hp
  obtain ⟨hz, hl⟩ := C.sv_spec v hv p hp
  have hw := isClosed_fst _ hz
  let τ : C.H := ⟨(C.lamB v hv)⁻¹, inv_mem (C.lamB_mem_H v hv)⟩
  have hι := isClosed_ι C.H τ _ hw
  refine ⟨?_, ?_⟩
  · show IsClosed {C.Rt σ⁻¹ (ι C.H τ (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) (C.sv v hv p).1))}
    exact isClosed_singleton_apply (sG C.H) (sG C.H) _ (C.Rt_over _) _ hι
  · show C.PtT (C.Rt σ⁻¹ (ι C.H τ (pullback.fst (X ↘ Spec (.of k)) (X ↘ Spec (.of k)) (C.sv v hv p).1))) =
      (C.PtT (ι C.H σ p.1))⁻¹
    rw [C.PtT_Rt _ _ hι, C.PtT_ι τ _ hw, C.PtT_ι σ _ hq, hl, Subgroup.coe_inv, mul_inv_rev]
    show (C.lamB v hv)⁻¹ * (C.lamB v hv * (C.lamT p.1)⁻¹) * (σ : Bir k X)⁻¹ = (C.lamT p.1)⁻¹ * (σ : Bir k X)⁻¹
    rw [inv_mul_cancel_left]

end StrictChunk

end RamanujanPetersson.JacChunk


end

-- ===== S4.Def_RP_JacComplete_Center =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)

For `x = algebraMap K[X] F X` and a nonempty finset `A ⊆ K`, the chart ring `B_A = chartRing x A`.
* `IsCenter R ψ`: the place `R` is `≤ 1` on `B_A` and `< 1` exactly on `ker ψ` (`ψ : B_A →ₐ[K] K`).
* `isCenter_restrict` / `isCenter_extend`: centers pass between `B_A ⊆ B_A'` (`B_A' ⊆ B_A[1/w]`, `wt` lemmas).
* `rfinG c : B_{c} ≃ₐ[K] Rfin K (SynF K F c)`, `ptSyn c ψ`, **`plc c ψ`** `:= (synPlace c).symm (inl (ptP (ptSyn c ψ)))`.
* **`isCenter_plc`**, **`eq_plc_of_isCenter`** (uniqueness), `isCenter_unique`, **`plc_eq_plc`** (chart independence).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw
open RamanujanPetersson.JacSym (chartRing wt chartRing_mono)

section Center

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c : K)

theorem rfinG_coe (y : chartRing (algebraMap K[X] F X) {c}) :
    ((rfinG c y : Rfin K (SynF K F c)) : SynF K F c) = synEquiv K F c y := rfl

variable [IsAlgClosed K]

theorem ptSyn_rfinG (ψ : chartRing (algebraMap K[X] F X) {c} →ₐ[K] K) (y : chartRing (algebraMap K[X] F X) {c}) :
    ptSyn c ψ (rfinG c y) = ψ y := by
  simp [ptSyn]

end Center

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJConv =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`

`F' = SynF K F c0` has coordinate `x' = 1/(x - c0)`. Every `w ∈ Rfin K F` has `x'^n w ∈ Rfin K F'`
(`exists_uc_pow_mul_chartRing`), so a `K`-point `e'` of `Rfin K F'` with `e'(x') ≠ 0` gives the `K`-point
`tpH e' : w ↦ e'(x'^n w)/e'(x')^n` of `Rfin K F` (`tp_eq`: independent of `n`), with the same place
(`synPlace_tpH`). `convSym`: a map `Sym^n(Rfin F') → R` with `N(x')` a unit becomes `Sym^n(Rfin F) → R`
(`liftPts`), with `divMap_Zdiv_convSym` for the divisors of its points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym

universe u

section AJConv

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem xPoly_coe (p : K[X]) : ((xPoly p : polyX K F) : F) = algebraMap K[X] F p := by
  rw [algebraMap_eq_aeval]
  exact (Polynomial.aeval_algHom_apply (polyX K F).val _ p).symm

theorem xPoly_surjective : Function.Surjective (xPoly (K := K) (F := F)) := by
  rintro ⟨y, hy⟩
  have hy' : y ∈ Algebra.adjoin K {algebraMap K[X] F X} := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  exact ⟨p, Subtype.ext (by rw [xPoly_coe, algebraMap_eq_aeval]; rfl)⟩

section ConvSym

end ConvSym

end AJConv

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Glue =====
section

/-!
# S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)

The charts `Spec Sym^g B_A` (`A` a nonempty finite subset of `k`) form a diagram of open immersions
(`Sym^g B_A' = (Sym^g B_A)[1/N w]`, file SymLoc), and the diagram is locally directed: a prime of `Sym^g B_K` that
avoids `N w_{K,I}` and `N w_{K,J}` avoids `N w_{K,I ∪ J}`, because `w_{K,I} w_{K,J} = w_{K,I ∪ J} w_{K,(I∖K) ∩ (J∖K)}`.
`Sym^g X` is the colimit (Mathlib's locally directed gluing).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace RamanujanPetersson.JacSym

section GlueAlg

end GlueAlg

section GlueScheme

universe u

variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]

variable (k) (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

instance isOpenImmersion_symDiagram {i j : (ChartIdx k)ᵒᵖ} (f : i ⟶ j) :
    IsOpenImmersion ((symDiagram k x g).map f) := by
  classical
  obtain ⟨c0, hc0⟩ := j.unop.2
  have h : j.unop.1 ⊆ i.unop.1 := leOfHom f.unop
  letI := (chartMap x g h).toRingHom.toAlgebra
  haveI := isLocalization_chartMap (g := g) hx.out h hc0
  exact IsOpenImmersion.of_isLocalization
    (normS k (g := g) (⟨wt x c0 (i.unop.1 \ j.unop.1), wt_mem_chartRing hx.out hc0 _⟩ : chartRing x j.unop.1))

instance isLocallyDirected_symDiagram : (symDiagram k x g ⋙ Scheme.forget).IsLocallyDirected where
  cond {i j l} fi fj xi xj hij := by
    classical
    obtain ⟨P, hP1, hP2⟩ := exists_prime_glue (g := g) hx.out l.unop.2 (show l.unop.1 ⊆ i.unop.1 from leOfHom fi.unop)
      (show l.unop.1 ⊆ j.unop.1 from leOfHom fj.unop) xi xj hij
    exact ⟨op ⟨i.unop.1 ∪ j.unop.1, i.unop.2.mono Finset.subset_union_left⟩,
      (homOfLE (show i.unop ≤ ⟨i.unop.1 ∪ j.unop.1, i.unop.2.mono Finset.subset_union_left⟩ from
        Finset.subset_union_left)).op,
      (homOfLE (show j.unop ≤ ⟨i.unop.1 ∪ j.unop.1, i.unop.2.mono Finset.subset_union_left⟩ from
        Finset.subset_union_right)).op, P, hP1, hP2⟩

/-- `Sym^g X`: the charts `Spec Sym^g B_A` glued along their common opens. -/
noncomputable def SymX : Scheme.{u} := Limits.colimit (symDiagram k x g)

instance isOpenImmersion_ι (A : (ChartIdx k)ᵒᵖ) : IsOpenImmersion (Limits.colimit.ι (symDiagram k x g) A) :=
  inferInstance

end GlueScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Cover =====
section

/-!
# S4-JacSymB, file G2: the structure morphism `Sym^g X → Spec k`, finite type, quasi-compact (L12)

`toSpecK` is induced by the `k`-algebra structures of the charts. It is locally of finite type (the chart rings are
finitely generated). `Sym^g X` is quasi-compact: for any `g + 1` distinct `c_j ∈ k` the singleton charts `{c_j}` cover
it. Algebraic core: for a prime `p` of `Sym^g B_A` some `N w_{c_j} ∉ p`, because a prime of `B_A` contains at most one of
the elements `w_c = (x - c)/(x - c0) = 1 + (c0 - c)/(x - c0)` (lying over + pigeonhole on the `g` factors).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace RamanujanPetersson.JacSym

section CoverAlg

end CoverAlg

section CoverScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

/-- The structure morphism `Sym^g X → Spec k`. -/
noncomputable def toSpecK : SymX k x g ⟶ Spec (CommRingCat.of k) := colimit.desc _ (toSpecKCocone k x g)

@[reassoc]
theorem ι_toSpecK (A : (ChartIdx k)ᵒᵖ) : colimit.ι (symDiagram k x g) A ≫ toSpecK k x g =
    Spec.map (CommRingCat.ofHom (algebraMap k (SymRing k (chartRing x A.unop.1) g))) :=
  colimit.ι_desc _ _

set_option backward.isDefEq.respectTransparency.types false in
instance locallyOfFiniteType_toSpecK [FiniteDimensional (IntermediateField.adjoin k {x}) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k {x}) F] : LocallyOfFiniteType (toSpecK k x g) := by
  change @LocallyOfFiniteType (colimit (symDiagram k x g)) _ (toSpecK k x g)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
    (Scheme.IsLocallyDirected.openCover (symDiagram k x g))]
  intro (A : (ChartIdx k)ᵒᵖ)
  have h : LocallyOfFiniteType (colimit.ι (symDiagram k x g) A ≫ toSpecK k x g) := by
    rw [ι_toSpecK]
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (SymRing k (chartRing x A.unop.1) g))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    have := finiteType_chartRing (k := k) hx.out A.unop.2
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact h

theorem exists_mem_range_ι_single (C : Finset k) (hC : g < C.card) (P : SymX k x g) :
    ∃ c ∈ C, P ∈ Set.range (colimit.ι (symDiagram k x g) (op ⟨{c}, Finset.singleton_nonempty c⟩)) := by
  classical
  obtain ⟨A, p, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (symDiagram k x g) P
  by_cases hCA : ∃ c ∈ C, c ∈ A.unop.1
  · obtain ⟨c, hcC, hcA⟩ := hCA
    refine ⟨c, hcC, (symDiagram k x g).map (homOfLE (show (⟨{c}, Finset.singleton_nonempty c⟩ : ChartIdx k) ≤ A.unop
      from Finset.singleton_subset_iff.mpr hcA)).op p, ?_⟩
    rw [← Scheme.Hom.comp_apply, colimit.w]
  · push Not at hCA
    obtain ⟨c0, hc0⟩ := A.unop.2
    let p' : PrimeSpectrum (SymRing k (chartRing x A.unop.1) g) := p
    haveI := p'.isPrime
    obtain ⟨c, hcC, hc⟩ := exists_not_mem_normS (g := g) hx.out hc0 C hC p'.asIdeal
    let A' : ChartIdx k := ⟨A.unop.1 ∪ {c}, A.unop.2.mono Finset.subset_union_left⟩
    have hsub : A.unop.1 ⊆ A'.1 := Finset.subset_union_left
    have e : A'.1 \ A.unop.1 = {c} := by
      change (A.unop.1 ∪ {c}) \ A.unop.1 = {c}
      rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_singleton_left]
      exact hCA c hcC
    have e' : (⟨wt x c0 (A'.1 \ A.unop.1), wt_mem_chartRing hx.out hc0 _⟩ : chartRing x A.unop.1) =
        ⟨wt x c0 {c}, wt_mem_chartRing hx.out hc0 _⟩ := Subtype.ext (by rw [e])
    obtain ⟨q, hq⟩ : p' ∈ Set.range (PrimeSpectrum.comap (chartMap x g hsub).toRingHom) := by
      letI := (chartMap x g hsub).toRingHom.toAlgebra
      haveI := isLocalization_chartMap (g := g) hx.out hsub hc0
      change p' ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (SymRing k (chartRing x A.unop.1) g) (SymRing k (chartRing x A'.1) g)))
      rw [PrimeSpectrum.localization_away_comap_range (SymRing k (chartRing x A'.1) g)
        (normS k (g := g) (⟨wt x c0 (A'.1 \ A.unop.1), wt_mem_chartRing hx.out hc0 _⟩ : chartRing x A.unop.1)),
        SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, e']
      exact hc
    let q' : (symDiagram k x g).obj (op A') := q
    have hp : (symDiagram k x g).map (homOfLE (show A.unop ≤ A' from hsub)).op q' = p := hq
    refine ⟨c, hcC, (symDiagram k x g).map (homOfLE (show (⟨{c}, Finset.singleton_nonempty c⟩ : ChartIdx k) ≤ A'
      from Finset.subset_union_right)).op q', ?_⟩
    rw [← hp, ← Scheme.Hom.comp_apply, colimit.w, ← Scheme.Hom.comp_apply, colimit.w]

instance compactSpace_symX [Infinite k] : CompactSpace (SymX k x g) := by
  classical
  obtain ⟨C, hC⟩ := Infinite.exists_subset_card_eq k (g + 1)
  have hcov : (Set.univ : Set (SymX k x g)) =
      ⋃ c ∈ C, Set.range (colimit.ι (symDiagram k x g) (op ⟨{c}, Finset.singleton_nonempty c⟩)) := by
    ext P
    simp only [Set.mem_univ, true_iff]
    obtain ⟨c, hc, h⟩ := exists_mem_range_ι_single k x g C (by omega) P
    exact Set.mem_iUnion₂.mpr ⟨c, hc, h⟩
  rw [← isCompact_univ_iff, hcov]
  refine C.isCompact_biUnion fun c _ => ?_
  haveI : CompactSpace ((symDiagram k x g).obj (op ⟨{c}, Finset.singleton_nonempty c⟩)) :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (SymRing k (chartRing x {c}) g)))
  exact isCompact_range (colimit.ι (symDiagram k x g) _).continuous

end CoverScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_Sep =====
section

/-!
# S4-JacSymB, file H1: `Sym^g X → Spec k` is separated (L12)

Template: Mathlib `ProjectiveSpectrum/Proper.lean` (`isSeparated`). For charts `A, A'` the overlap of `Spec S_A` and
`Spec S_A'` in `Sym^g X` is `Spec S_{A ∪ A'}` (`isPullback_ι_ι`, from `ι_eq_ι_iff`), and
`S_A ⊗_k S_A' → S_{A ∪ A'}` is surjective: `S_{A ∪ A'} = S_A[1/N w]` and `1/N w = N(1/w)` comes from `S_A'`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

section SepAlg

end SepAlg

section SepScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

omit hx in
theorem symDiagram_map {i j : (ChartIdx k)ᵒᵖ} (f : i ⟶ j) :
    (symDiagram k x g).map f = Spec.map (CommRingCat.ofHom (chartMap x g (leOfHom f.unop)).toRingHom) :=
  rfl

theorem isPullback_ι_ι [DecidableEq k] (i j : (ChartIdx k)ᵒᵖ) :
    IsPullback ((symDiagram k x g).map (homOfLE (show i.unop ≤ unionIdx k i j from Finset.subset_union_left)).op)
      ((symDiagram k x g).map (homOfLE (show j.unop ≤ unionIdx k i j from Finset.subset_union_right)).op)
      (colimit.ι (symDiagram k x g) i) (colimit.ι (symDiagram k x g) j) := by
  refine IsOpenImmersion.isPullback _ _ _ _ (by rw [colimit.w, colimit.w]) ?_
  apply TopologicalSpace.Opens.ext
  ext P
  simp only [Scheme.Hom.coe_preimage, Scheme.Hom.coe_opensRange, Set.mem_preimage, Set.mem_range]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨l, fi, fj, y, hy1, hy2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (symDiagram k x g)).mp hq
    have hU : unionIdx k i j ≤ l.unop := Finset.union_subset (leOfHom fi.unop) (leOfHom fj.unop)
    refine ⟨(symDiagram k x g).map (homOfLE hU).op y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp]
    have e : (homOfLE hU).op ≫ (homOfLE (show j.unop ≤ unionIdx k i j from Finset.subset_union_right)).op = fj :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [e, hy2]
  · rintro ⟨y, rfl⟩
    exact ⟨(symDiagram k x g).map (homOfLE (show i.unop ≤ unionIdx k i j from Finset.subset_union_left)).op y, by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, colimit.w, colimit.w]⟩

omit hx in
theorem overlap_fst [DecidableEq k] (i j : (ChartIdx k)ᵒᵖ) :
    (symDiagram k x g).map (homOfLE (show i.unop ≤ unionIdx k i j from Finset.subset_union_left)).op =
      Spec.map (CommRingCat.ofHom ((overlapHom k x g i j).hom.comp Algebra.TensorProduct.includeLeftRingHom)) := by
  rw [symDiagram_map]
  congr 1
  ext a
  simp [overlapHom]

omit hx in
theorem overlap_snd [DecidableEq k] (i j : (ChartIdx k)ᵒᵖ) :
    (symDiagram k x g).map (homOfLE (show j.unop ≤ unionIdx k i j from Finset.subset_union_right)).op =
      Spec.map (CommRingCat.ofHom ((overlapHom k x g i j).hom.comp (Algebra.TensorProduct.includeRight :
        SymRing k (chartRing x j.unop.1) g →ₐ[k] _).toRingHom)) := by
  rw [symDiagram_map]
  congr 1
  ext a
  simp [overlapHom]

end SepScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacComplete_AJSurj =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJSurj` (L19 route AJ: K-point surjectivity of `Σ [Q_i] - g [P0]`)

Over an algebraically closed `K`, with `g` the genus:
* `exists_sum_single_of_nonneg`: an effective divisor of degree `n` is a sum of `n` places;
* **`exists_eff_rep P0 hc`**: every class `c ∈ Pic⁰` is `Σ_{i < g} [t_i] - g • [P0]` (Riemann's inequality).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.JacLaw RamanujanPetersson.RR

section AJSurj

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- An effective divisor of degree `n` is a sum of `n` places. -/
theorem exists_sum_single_of_nonneg : ∀ (n : ℕ) {D : Places.Divisor K F}, 0 ≤ D → D.deg = n →
    ∃ t : Fin n → Places.Place K F, D = ∑ i, Finsupp.single (t i) (1 : ℤ)
  | 0, D, hD, hd => ⟨Fin.elim0, by
      rw [eq_zero_of_nonneg_of_deg hD (by simpa using hd)]; simp⟩
  | n + 1, D, hD, hd => by
    classical
    have hne : D ≠ 0 := by
      rintro rfl
      rw [deg_zero'] at hd
      omega
    obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra h
      push_neg at h
      exact hne (Finsupp.ext h)
    have hv0 : 0 ≤ D v := by
      have := Finsupp.le_def.1 hD v
      simpa using this
    have hD' : 0 ≤ D - Finsupp.single v 1 := by
      rw [Finsupp.le_def]
      intro w
      have hw0 := Finsupp.le_def.1 hD w
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply] at hw0 ⊢
      by_cases hw : w = v
      · subst hw
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_apply, if_neg (Ne.symm hw)]
        omega
    have hd' : (D - Finsupp.single v 1).deg = ((n : ℕ) : ℤ) := by
      rw [PlacesK.Divisor.deg_sub, hd, deg_single_one]
      push_cast
      ring
    obtain ⟨t, ht⟩ := exists_sum_single_of_nonneg n hD' hd'
    refine ⟨Fin.cons v t, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← ht]
    abel

end AJSurj

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacSymB_Exist =====
section

/-!
# S4-JacSymB, file H2c': `Sym^g X → Spec k` is universally closed and proper (L12)

Valuative existence: a `K`-point of `Sym^g X` lies in a singleton chart `{c}` (`exists_mem_range_ι_single`); the
ring-level lemma `exists_valuative_lift` moves it to the chart `{d}` where the `O`-point exists. With quasi-compactness
(Cover), separatedness (Sep) and local finite type (Cover) this gives `IsProper (toSpecK k x g)`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace RamanujanPetersson.JacSym

section ExistScheme

universe u

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (x : F) (g : ℕ) [hx : Fact (Transcendental k x)]

include hx

set_option backward.isDefEq.respectTransparency.types false in
theorem valuativeCriterion_existence_toSpecK [Infinite k] : ValuativeCriterion.Existence (toSpecK k x g) := by
  classical
  rintro ⟨O, K, i₁, i₂, w⟩
  obtain ⟨C, hC⟩ := Infinite.exists_subset_card_eq k (g + 1)
  obtain ⟨c, -, hc⟩ := exists_mem_range_ι_single k x g C (by omega) (i₁ (IsLocalRing.closedPoint K))
  have hrange : Set.range i₁ ⊆
      Set.range (colimit.ι (symDiagram k x g) (op ⟨{c}, Finset.singleton_nonempty c⟩)) := by
    rintro _ ⟨y, rfl⟩
    obtain rfl := Subsingleton.elim y (IsLocalRing.closedPoint K)
    exact hc
  have hoi := isOpenImmersion_ι k x g (op ⟨{c}, Finset.singleton_nonempty c⟩)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (SymRing k (chartRing x {c}) g)),
      ψ ≫ colimit.ι (symDiagram k x g) (op ⟨{c}, Finset.singleton_nonempty c⟩) = i₁ :=
    ⟨@IsOpenImmersion.lift _ _ _ _ _ hoi hrange, @IsOpenImmersion.lift_fac _ _ _ _ _ hoi hrange⟩
  have H : Spec.preimage i₂ ≫ CommRingCat.ofHom (algebraMap O K) =
      CommRingCat.ofHom (algebraMap k (SymRing k (chartRing x {c}) g)) ≫ Spec.preimage ψ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    calc Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ i₂ = i₁ ≫ toSpecK k x g := w.w.symm
      _ = (ψ ≫ colimit.ι (symDiagram k x g) (op ⟨{c}, Finset.singleton_nonempty c⟩)) ≫ toSpecK k x g :=
          (congrArg (fun f => f ≫ toSpecK k x g) hψ).symm
      _ = ψ ≫ colimit.ι (symDiagram k x g) (op ⟨{c}, Finset.singleton_nonempty c⟩) ≫ toSpecK k x g :=
          Category.assoc _ _ _
      _ = ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (SymRing k (chartRing x {c}) g))) :=
          whisker_eq ψ (ι_toSpecK k x g (op ⟨{c}, Finset.singleton_nonempty c⟩))
  have hμ : ∀ a, algebraMap O K ((Spec.preimage i₂).hom a) =
      (Spec.preimage ψ).hom (algebraMap k (SymRing k (chartRing x {c}) g) a) := fun a => by
    have := congrArg (fun f => f.hom a) H
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using this
  obtain ⟨d, φ', φ'', hφ'c, hφ'', hμ''⟩ :=
    exists_valuative_lift (g := g) hx.out c (Spec.preimage i₂).hom (Spec.preimage ψ).hom hμ
  have hw1 : Spec.map (CommRingCat.ofHom (chartMap x g
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c {d}))).toRingHom) ≫
      colimit.ι (symDiagram k x g) (op ⟨{c}, Finset.singleton_nonempty c⟩) =
      colimit.ι (symDiagram k x g) (op ⟨{c, d}, Finset.insert_nonempty c {d}⟩) :=
    colimit.w (symDiagram k x g) (homOfLE (show (⟨{c}, Finset.singleton_nonempty c⟩ : ChartIdx k) ≤
      ⟨{c, d}, Finset.insert_nonempty c {d}⟩ from Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c {d}))).op
  have hw2 : Spec.map (CommRingCat.ofHom (chartMap x g (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))).toRingHom) ≫
      colimit.ι (symDiagram k x g) (op ⟨{d}, Finset.singleton_nonempty d⟩) =
      colimit.ι (symDiagram k x g) (op ⟨{c, d}, Finset.insert_nonempty c {d}⟩) :=
    colimit.w (symDiagram k x g) (homOfLE (show (⟨{d}, Finset.singleton_nonempty d⟩ : ChartIdx k) ≤
      ⟨{c, d}, Finset.insert_nonempty c {d}⟩ from
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))).op
  have e1 : Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ Spec.map (CommRingCat.ofHom φ'') =
      Spec.map (CommRingCat.ofHom φ') ≫ Spec.map (CommRingCat.ofHom (chartMap x g (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))).toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hφ'']
  have e2 : Spec.map (CommRingCat.ofHom φ') ≫ Spec.map (CommRingCat.ofHom (chartMap x g
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c {d}))).toRingHom) = ψ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ'c, CommRingCat.ofHom_hom, Spec.map_preimage]
  refine ⟨⟨Spec.map (CommRingCat.ofHom φ'') ≫ colimit.ι (symDiagram k x g) (op ⟨{d}, Finset.singleton_nonempty d⟩),
    ?_, ?_⟩⟩
  · calc Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ Spec.map (CommRingCat.ofHom φ'') ≫
          colimit.ι (symDiagram k x g) (op ⟨{d}, Finset.singleton_nonempty d⟩)
        = (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ Spec.map (CommRingCat.ofHom φ'')) ≫
          colimit.ι (symDiagram k x g) (op ⟨{d}, Finset.singleton_nonempty d⟩) := (Category.assoc _ _ _).symm
      _ = Spec.map (CommRingCat.ofHom φ') ≫
          colimit.ι (symDiagram k x g) (op ⟨{c, d}, Finset.insert_nonempty c {d}⟩) := by
          rw [e1, Category.assoc, hw2]
      _ = ψ ≫ colimit.ι (symDiagram k x g) (op ⟨{c}, Finset.singleton_nonempty c⟩) := by
          rw [← hw1, ← Category.assoc, e2]
      _ = i₁ := hψ
  · calc (Spec.map (CommRingCat.ofHom φ'') ≫ colimit.ι (symDiagram k x g) (op ⟨{d}, Finset.singleton_nonempty d⟩)) ≫
          toSpecK k x g
        = Spec.map (CommRingCat.ofHom φ'') ≫ colimit.ι (symDiagram k x g) (op ⟨{d}, Finset.singleton_nonempty d⟩) ≫
          toSpecK k x g := Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom φ'') ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (SymRing k (chartRing x {d}) g))) :=
          whisker_eq _ (ι_toSpecK k x g (op ⟨{d}, Finset.singleton_nonempty d⟩))
      _ = i₂ := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hμ'', CommRingCat.ofHom_hom, Spec.map_preimage]

end ExistScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacFrob_SigPl =====
section

/-!
# S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`

* `frK : k-bar ≃+* k-bar`, `c ↦ c ^ q`; `ratFr ρ` and `oinfMap ρ`: a ring endomorphism `ρ` of `K`
  acting coefficientwise on `K(x)` and on `O_∞(K)`;
* `sigRfin, sigRinf`: the arithmetic Frobenius `σ` preserves `Rfin` and `Rinf` (semilinearly);
* `sigPl : Place ≃ Place` with `ord_sigPl : (sigPl P).ord f = P.ord (σ⁻¹ f)` (so `sigPl = σ_*`);
* `sigD := Finsupp.domCongr sigPl` with `div_sig : div (σ f) = sigD (div f)` and `deg_sigD`;
* `sigPic : PicK ≃+ PicK` with `sigPic_mk`, `degPicK_sigPic`, `sigPic_mem_Pic0K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places RamanujanPetersson.JacComplete

section Generic

end Generic

section Frob

end Frob

section Transport

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F Ω}

theorem mem_Rfin_of (τ : Fbar Fq F Ω →+* Fbar Fq F Ω) (ρ : kbar Fq Ω →+* kbar Fq Ω)
    (hc : ∀ c, τ (algebraMap (kbar Fq Ω) (Fbar Fq F Ω) c) = algebraMap (kbar Fq Ω) (Fbar Fq F Ω) (ρ c))
    (hx : τ (xbar Fq F Ω) = xbar Fq F Ω) {z : Fbar Fq F Ω}
    (hz : z ∈ FunctionField.ringOfIntegers (kbar Fq Ω) (Fbar Fq F Ω)) :
    τ z ∈ FunctionField.ringOfIntegers (kbar Fq Ω) (Fbar Fq F Ω) :=
  IsIntegral.map_of_comp_eq (mapRingHom ρ) τ (comp_poly_of τ ρ hc hx) hz

end Transport

section SigPl

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : constField Fq F = ⊥)

/-- `σ` on the finite ring `Rfin = k-bar[x]`-integral closure. -/
noncomputable def sigRfin : Rfin (kbar Fq Ω) (Fbar Fq F Ω) ≃+* Rfin (kbar Fq Ω) (Fbar Fq F Ω) :=
  restrEquiv (FunctionField.ringOfIntegers (kbar Fq Ω) (Fbar Fq F Ω)) (sig Fq F Ω hk).toRingEquiv
    (fun _ hz => mem_Rfin_of (sig Fq F Ω hk : Fbar Fq F Ω →+* Fbar Fq F Ω) (frK Fq Ω : kbar Fq Ω →+* kbar Fq Ω)
      (sig_kbar Fq F Ω hk) (sig_xbar Fq F Ω hk) hz)
    (fun _ hz => mem_Rfin_of ((sig Fq F Ω hk).symm : Fbar Fq F Ω →+* Fbar Fq F Ω)
      ((frK Fq Ω).symm : kbar Fq Ω →+* kbar Fq Ω) (sigsymm_kbar Fq F Ω hk) (sigsymm_xbar Fq F Ω hk) hz)

end SigPl

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_IntersectB_Pen9 =====
section

/-!
# S4-IntersectB, file Pen9: the intersection form respects linear equivalence (L34, B4)

* `support_effI_ne_top`: `effI D` of a Weil divisor has a proper support.
* `inumZ_cons_effI'`: slot-`0` expansion of `effI D` for any Weil divisor (positive parts).
* `inumZ_pencil`: `inumZ (effI (div f), E) = inumZ (effI (-div f), E)`.
* `iform_cons`: slot-`0` expansion of `iform`.
* `iform_cons_div`, `iform_update_div`: `iform` vanishes with a principal divisor in any slot.
* `iform_linEquiv`, `iform_linEquiv_all`: `iform` is invariant under linear equivalence.
-/

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj CartesianMonoidalCategory Limits
  TopologicalSpace

namespace RamanujanPetersson.IntersectB

open RamanujanPetersson.JacDivisors RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA

section Top

end Top

section Iform

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left] [IsLocallyNoetherian A.left]

/-- **B4** for `inumZ`: zeros and poles of `f` give the same intersection number. -/
theorem inumZ_pencil (hufd : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x))
    (n : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ (n + 1 : ℕ)) {f : A.left.functionField}
    (hf : f ≠ 0) (E : Fin n → A.left.IdealSheafData) :
    inumZ A (n + 1) hdim (Fin.cons (effI (div A.left f)) E : Fin (n + 1) → A.left.IdealSheafData) =
      inumZ A (n + 1) hdim
        (Fin.cons (effI (-div A.left f)) E : Fin (n + 1) → A.left.IdealSheafData) := by
  by_cases hf1 : f = 1
  · subst hf1
    rw [RamanujanPetersson.JacDivisors.div_one, neg_zero]
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  by_cases hE : ∀ j, (E j).support ≠ ⊤
  · have hW := div_mem_weilDivisors f
    have h1 := cons_support_ne_top A
      (support_effI_ne_top _ hW (support_finite_of_compact _)) hE
    have h2 := cons_support_ne_top A
      (support_effI_ne_top _ (neg_mem hW) (support_finite_of_compact _)) hE
    rw [inumZ_of A _ hdim _ h1, inumZ_of A _ hdim _ h2, inum_pencil A n hdim hufd hf hf1 E h1 h2]
  · rw [inumZ_cons_of_not A n hdim hE, inumZ_cons_of_not A n hdim hE]

end Iform

end RamanujanPetersson.IntersectB


end

-- ===== S4.Def_RP_JacSymB_Reg =====
section

/-!
# S4-JacSymB, file E3: `Sym^g` of a smooth affine curve is regular at closed points (L11)

For a Dedekind domain `B` of finite type over an algebraically closed field `k` (not a field), the local ring of
`Sym^g B` at every maximal ideal is a regular local ring of dimension `g`. The maximal ideal is generated modulo `M^2`
by the `g` elementary symmetric functions of the étale coordinate (files Coord, Ker2, Poly), Nakayama gives `g`
generators, and the height chain (file Height) gives dimension `≥ g`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section Reg

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra k B]
  [Algebra.FiniteType k B] {g : ℕ}

/-- **L11.** The local ring of `Sym^g X` at every closed point is a regular local ring of dimension `g`. -/
theorem isRegularLocalRing_symRing (hB : ¬ IsField B) (M : Ideal (SymRing k B g)) [M.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime M) ∧ ringKrullDim (Localization.AtPrime M) = g := by
  obtain ⟨y, hyM, hle⟩ := le_span_sup_sq hB M
  refine isRegular_of_le_span_sup_sq (algebraMap (SymRing k B g) (Localization.AtPrime M) ∘ y) (fun j => ?_) ?_
    (le_ringKrullDim_localization hB M)
  · rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hyM j)
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    refine (Ideal.map_mono hle).trans ?_
    rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp]

end Reg

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_ThetaCube_Rank =====
section

/-!
# S4-ThetaCube, file Rank (D-B4, part 1): the slices do not vanish
* `ord_sub_cval_pos`: `f - f(q)` vanishes at `q` (the 2 x 2 case of `ord_slice_pos`);
* `ord_pos_sum`: sums of functions vanishing at a place vanish there;
* `comb_mem_LFK`: a `K`-combination of the `h l` whose values vanish at the points lies in `L(H - Σ pts)`;
* **`det_ne_zero_of_ker`**, `det_ne_zero_of_ker0`: the linear algebra (rank-nullity).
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

section Rank

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- Functions vanishing at `P` are closed under finite sums. -/
theorem ord_pos_sum {ι : Type*} (P : Place K F) (s : Finset ι) (t : ι → F)
    (ht : ∀ l ∈ s, t l = 0 ∨ 0 < P.ord (t l)) : (∑ l ∈ s, t l) = 0 ∨ 0 < P.ord (∑ l ∈ s, t l) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (Finset.sum_empty)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases h0 : t a = 0
    · rw [h0, zero_add]
      exact ih fun l hl => ht l (Finset.mem_insert_of_mem hl)
    have hpos := (ht a (Finset.mem_insert_self a s)).resolve_left h0
    by_cases hs0 : ∑ l ∈ s, t l = 0
    · rw [hs0, add_zero]
      exact Or.inr hpos
    have hs := (ih fun l hl => ht l (Finset.mem_insert_of_mem hl)).resolve_left hs0
    by_cases hsum : t a + ∑ l ∈ s, t l = 0
    · exact Or.inl hsum
    exact Or.inr (lt_of_lt_of_le (lt_min hpos hs) (PlacesK.Place.ord_add (K := K) (F := F) (P := P) h0 hs0 hsum))

end Rank

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_JacFrob_Val2 =====
section

/-!
# S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`

Generic:
* `ptOf_comp_xMap`, `symPt_comp_symMap`, `ptSet_comp_symMap`: the support of `y ∘ symMap f` is `(supp y) ∘ f`;
* `thetaK`, `psiJ_kpt`: `psiJ (kpt y) = [Z(y|S_g)] - [Θ]`; `cls_of_kpt`, `cls_mor`, `cls_mor_hom`: classes of `a` and `a ≫ mor φ hφ`.

For `J = J_{F-bar}` over `k-bar`:
* `PhiR_eq_pow`: `Φ b = (σ⁻¹ b)^q` on `Rfin`; `ptP_comp_PhiR`: the place of `χ ∘ Φ` is `σ_*` of the place of `χ`;
* `comp_PhiR_injective`, `Zdiv_image_PhiR`, `Zdiv_ptSet_PhiS`: `Z(y ∘ Φ_S) = σ_* Z(y)`;
* `cTheta = σ_*[Θ] - [Θ] ∈ Pic⁰`; **`jacPicEquiv_piJ0`**: `[a ≫ π_J⁰] = σ_*[a] + cTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory IsDedekindDomain
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR
open RamanujanPetersson.PicDescent

universe u

section SymPt

end SymPt

section Gen

end Gen

section Spec

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω] (hk : Places.constField Fq F = ⊥)

set_option synthInstance.maxHeartbeats 100000 in
theorem PhiR_eq_pow (b : Places.Rfin (kbar Fq Ω) (Fbar Fq F Ω)) :
    PhiR Fq F Ω hk b = (sigRfin Fq F Ω hk).symm b ^ Fintype.card Fq :=
  Subtype.ext (by rw [coe_PhiR, Phi_apply', SubmonoidClass.coe_pow]; rfl)

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

end Pow

/-! ### `theta` -/

section Theta

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K) [FiniteDimensional K E]

theorem theta_kE (σ : Pi1 A E) (x : maxUnram A K) :
    kE A K E hE (theta A K E hE σ x) = σ (kE A K E hE x) := by
  show (jE A K E hE).symm (eExt hE ((eExt hE).symm (jE A K E hE (σ ((jE A K E hE).symm (eExt hE x)))))) =
    σ ((jE A K E hE).symm (eExt hE x))
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]

theorem theta_mem_pi1geo_iff (q : ℕ) (σ : Pi1 A E) :
    theta A K E hE σ ∈ pi1geo A K q ↔ σ ∈ pi1geo A E q :=
  fixConst_iff_of_conj (kE A K E hE) q (fun x => theta A K E hE σ x) (fun y => σ y)
    (fun x => (theta_kE A K E hE σ x).symm)

theorem theta_isFrobLift_iff (q : ℕ) (σ : Pi1 A E) :
    IsFrobLift A K q (theta A K E hE σ) ↔ IsFrobLift A E q σ :=
  frobConst_iff_of_conj (kE A K E hE) q (fun x => theta A K E hE σ x) (fun y => σ y)
    (fun x => (theta_kE A K E hE σ x).symm)

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

/-- `σ ↦ e σ e⁻¹` for `e = equivOfEq h`. -/
def pi1CongrEquiv (h : maxUnram A K = maxUnram B K) : Pi1 A K ≃* Pi1 B K :=
  (IntermediateField.equivOfEq h).autCongr

theorem pi1CongrEquiv_conj (h : maxUnram A K = maxUnram B K) (σ : Pi1 A K) (x : maxUnram A K) :
    pi1CongrEquiv h σ (IntermediateField.equivOfEq h x) = IntermediateField.equivOfEq h (σ x) := by
  rw [pi1CongrEquiv, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply]

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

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

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K) [FiniteDimensional K E]

theorem theta_val (σ : Pi1 A E) (x : maxUnram A K) :
    ((theta A K E hE σ x : maxUnram A K) : AlgebraicClosure K) =
      ιE K E ((σ ((jE A K E hE).symm (eExt hE x)) : maxUnram A E) : AlgebraicClosure E) := by
  rw [theta_apply]
  exact jE_val A K E hE _

end ValGen

section EqVal

end EqVal

section CongrVal

end CongrVal

section ChartGen

end ChartGen

section ChartE2

/-! ### The chart of `E` over `∞` -/

/-! ### Boundary primes and inertia -/

end ChartE2

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_H2 =====
section

/-!
# S4-PD (4): the cone's `H²` is `H²_c = M_Γ`, with Frobenius

From a `ResHyp` (E4S): `h2Equiv : H²(K(M)) ≃ M_Γ` (`topEquiv`, then `coinvRes` = `(cokResEquiv ⊗ 1)_{Gf}`, then
`coinvG`), and `h2Equiv_frob`: it carries the cone Frobenius `frobH2K` to `frobH2c ψ c` (`c • ρ(ψ)` on `M_Γ`) under
the twist hypothesis `hTW` of `cokResEquiv_frob`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

noncomputable section

open CurveCoh MonoidAlgebra Representation TensorProduct

section H2

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] [Fintype Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {π : G →* Gf} {Γ : Subgroup G} [Γ.Normal] {S : Type} [Fintype S] [DecidableEq S]
  {I : S → Subgroup G} [Fintype (Γ.map π)] [∀ s, Fintype ((Γ ⊓ I s).map π)]
  (hπ : IsOpen (π.ker : Set G)) {M : Type} [AddCommGroup M] [Module Λ M] (τ : Representation Λ Gf M)

namespace ResHyp

variable (H : ResHyp Λ π Γ I)

variable [Finite Λ] [Finite M] {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0)
  (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)

include hall in
/-- **Frobenius on the cone's `H²` is `c • ρ(ψ)` on `M_Γ`** (for the geometric Frobenius `c = q`: `M_Γ(-1)`). -/
theorem h2Equiv_frob (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h) (c : Λ)
    (hD : ∀ s d, d ∈ (Γ ⊓ I (t s)).map π ↔ π (ψ * h s) * d * (π (ψ * h s))⁻¹ ∈ (Γ ⊓ I s).map π)
    (ht : Function.Bijective t)
    (hTW : ∀ s (e : Z1 (regRep Λ π) (Γ ⊓ I (t s))),
      (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (conjSub (ψ * h s) (bdry_mem Γ I ψ t h hI s) (H.sg s)) =
        c • (e : ↥(Γ ⊓ I (t s)) → MonoidAlgebra Λ Gf) (H.sg (t s)))
    (x : H2K (τ.comp π) Γ I (isOpen_comp_ker π τ hπ)) :
    H.h2Equiv hπ τ hΛ hall hallI (frobH2K (τ.comp π) Γ I ψ t h (isOpen_comp_ker π τ hπ) hI x) =
      frobH2c (τ.comp π) Γ ψ c (H.h2Equiv hπ τ hΛ hall hallI x) := by
  have key : ∀ (e : (s : S) → Z1 (regRep Λ π) (Γ ⊓ I s)) (m : M),
      H.h2Equiv hπ τ hΛ hall hallI (frobH2K (τ.comp π) Γ I ψ t h (isOpen_comp_ker π τ hπ) hI
        (Submodule.Quotient.mk (iso2 π Γ I hπ τ hΛ hallI (Coinvariants.mk _ (e ⊗ₜ m))))) =
      frobH2c (τ.comp π) Γ ψ c (H.h2Equiv hπ τ hΛ hall hallI
        (Submodule.Quotient.mk (iso2 π Γ I hπ τ hΛ hallI (Coinvariants.mk _ (e ⊗ₜ m))))) := by
    intro e m
    rw [frobH2K_mk, ← iso2_frob_mk (π := π) (Γ := Γ) (I := I) (ψ := ψ) (t := t) (h := h) (hI := hI) (p := e) (m := m),
      H.h2Equiv_mk, H.h2Equiv_mk, H.cokResEquiv_frob hπ ψ t h hI c hD ht hTW e]
    obtain ⟨a, ha⟩ := Coinvariants.mk_surjective _ (H.cokResEquiv hπ (Submodule.Quotient.mk e))
    rw [← ha, lftΓ_mk, ← TensorProduct.smul_tmul', map_smul, map_smul, coinvG_mk, coinvG_mk, frobH2c_mk,
      map_mul τ.asAlgebraHom, Module.End.mul_apply, asAlgebraHom_single_one]
    rfl
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := (iso2 π Γ I hπ τ hΛ hallI).surjective y
  induction z using Coinvariants.induction_on with
  | h w =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, Submodule.Quotient.mk_zero]
    | tmul e m => exact key e m
    | add w w' hw hw' =>
      simp only [map_add, Submodule.Quotient.mk_add] at hw hw' ⊢
      rw [hw, hw']

end ResHyp

end H2

end

end PerfectCx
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

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K)

/-- The fixing group of a finite `E ⊆ K_U` is open. -/
theorem isOpen_range_theta [FiniteDimensional K E] :
    IsOpen ((theta A K E hE).range : Set (Pi1 A K)) := by
  let b := Module.finBasis K E
  let W : Set (Pi1 A K) :=
    ⋂ i, (fixElt A K ⟨(b i : AlgebraicClosure K), hE (b i).2⟩ : Set (Pi1 A K))
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => fixElt_isOpen A K _
  have heq : ((theta A K E hE).range : Set (Pi1 A K)) = W := by
    ext τ
    rw [SetLike.mem_coe, mem_range_theta A K E hE τ]
    constructor
    · intro h
      exact Set.mem_iInter.2 fun i => h _ (b i).2
    · intro h x hx
      have hi : ∀ i, τ (IntermediateField.inclusion hE (b i)) = IntermediateField.inclusion hE (b i) :=
        fun i => Set.mem_iInter.1 h i
      have hlin : τ.toLinearMap ∘ₗ (IntermediateField.inclusion hE).toLinearMap =
          (IntermediateField.inclusion hE).toLinearMap :=
        b.ext fun i => hi i
      exact LinearMap.congr_fun hlin ⟨x, hx⟩
  rw [heq]
  exact hW

end RangeOpen

section CurveTr

end CurveTr

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_C_SWB =====
section

/-!
# S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor

For `ι : G →* Gf` injective and a representation `τ` of `Gf` on a finite-dimensional `M` over a field in which the
orders of the wild groups `ι(G_{Q,j+1})` are invertible: **`card_mul_swanQ`**:
`|I_Q| Sw_Q(τ ∘ ι) = Σ_{j < J} |W_Q(j)| (dim M - dim M_{ι W_Q(j)})`, with `Sw_Q` S4-Swan's `RamFn.swan` of `locQ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical Module

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)

section SWB

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]
variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {Gf : Type*} [Group Gf] [Fintype Gf]
  (ι : G →* Gf) (τ : Representation k Gf M)

/-- **`|I_Q| Sw_Q = Σ_j |W_Q(j)| (dim M - dim M_{ι W_Q(j)})`**. -/
theorem card_mul_swanQ [FiniteDimensional k M] (Q : HeightOneSpectrum (Rinf Fq L))
    (hl : ∀ j, (Fintype.card ((lowerQ Fq K L G Q (j + 1)).map ι) : k) ≠ 0) :
    letI := actRinf Fq K L G
    (Nat.card (Q.asIdeal.inertia G) : ℚ) * swanQ Fq K L G ι τ Q =
      ∑ j ∈ Finset.range (Jbd Fq L G), ((WQ Fq K L G Q j).card : ℚ) *
        ((finrank k M : ℚ) - finrank k (Representation.Coinvariants
          (τ.comp ((lowerQ Fq K L G Q (j + 1)).map ι).subtype))) := by
  letI := actRinf Fq K L G
  rw [swanQ, Swan.RamFn.swan_eq_range _ _ (top_le_Jbd Fq K L G Q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hI : (Nat.card (Q.asIdeal.inertia G) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hW : ((WQ Fq K L G Q j).card : ℚ) = Nat.card ((locQ Fq K L G Q).ramFn.lower (j + 1)) := by
    rw [card_WQ, lowerQ, Subgroup.card_map_of_injective (Q.asIdeal.inertia G).subtype_injective]
  have hd := finrank_coinv_subgroup τ _ (hl j)
  rw [← finrank_fixd_lowerQ Fq K L G ι τ Q j] at hd
  have hle := Submodule.finrank_le (Swan.fixd ((τ.comp ι).comp (Q.asIdeal.inertia G).subtype)
    ((locQ Fq K L G Q).ramFn.lower (j + 1)))
  rw [hW, hd, Swan.cod, Nat.cast_sub hle]
  field_simp

end SWB

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Scl =====
section

/-!
# S4-GOS-B, part Scl: Riemann-Roch data over a larger constant field (O6d, constant-field glue)

Two Riemann-Roch data `d1 : Data Fq F ι1`, `d2 : Data k F ι2` for a tower `Fq ⊆ k ⊆ F`, with a bijection
`e : ι2 ≃ ι1` of the places, equal valuations and `deg₁ (e i) = n deg₂ i`, `n = [k : Fq]`:

* `LD_scl`, `ell_scl`: `L₁(D) = L₂(D ∘ e)` and `ℓ₁(D) = [k : Fq] ℓ₂(D ∘ e)`;
* `degD_scl`: `deg₁ D = n deg₂ (D ∘ e)`;
* `gamma_scl`, **`genus_scl`**: `γ₁ = n γ₂` and `g₁ = n g₂`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.GOS

open RR

section Scl

variable {Fq k F ι1 ι2 : Type*} [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Field F] [Algebra Fq k]
  [Algebra k F] [Algebra Fq F] [IsScalarTower Fq k F] (d1 : Data Fq F ι1) (d2 : Data k F ι2) (e : ι2 ≃ ι1)
  (hv : ∀ i, d1.v (e i) = d2.v i)

variable (n : ℕ) (hdeg : ∀ i, d1.deg (e i) = n * d2.deg i)

include hv hdeg in
theorem gamma_scl (hd1 : d1.Axioms) (hd2 : d2.Axioms) (hn : Module.finrank Fq k = n) :
    d1.gamma = n * d2.gamma := by
  have key : ∀ D : ι1 →₀ ℤ, d1.degD D - d1.ell D =
      n * (d2.degD (D.equivMapDomain e.symm) - d2.ell (D.equivMapDomain e.symm)) := by
    intro D
    rw [degD_scl d1 d2 e n hdeg, ell_scl d1 d2 e hv, hn]
    push_cast
    ring
  apply le_antisymm
  · obtain ⟨D0, h0⟩ := Data.exists_gamma hd1
    rw [← h0, key]
    exact mul_le_mul_of_nonneg_left (Data.defect_le_gamma hd2 _) (by positivity)
  · obtain ⟨D0, h0⟩ := Data.exists_gamma hd2
    have h := Data.defect_le_gamma hd1 (D0.equivMapDomain e)
    have hD : (D0.equivMapDomain e).equivMapDomain e.symm = D0 := by
      ext i
      simp [Finsupp.equivMapDomain_apply]
    rw [key, hD, h0] at h
    exact h

end Scl

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_GOS_B_GCnt =====
section

/-!
# S4-GOS-B, part GCnt: subgroup sums of the point counts on the concrete cover (O6c)

`K = RatFunc 𝔽_q`, `M ⊆ K_U` finite Galois and unramified over `R_fin(K)`, `π : π_1 → Gf` with kernel `π_1(M)` and
`π` surjective, `ι = iotaG : Gal(M/K) ≅ Gf`. For `H ≤ Gal(M/K)`, `E' = M^H`, `m > 0`:
**`sum_ptSeq_map`**: `Σ_{h ∈ ι H} ptSeq h m = |ι H| · weilSeq E' m` (`= |H| · #Hom_{𝔽_q}(R_fin(E'), 𝔽_{q^m})`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz CupDuality CP4a

section GCnt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p]

variable {M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M] [IsGalois (RatFunc Fq) M] (hMU : M ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) →* Gf) (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup) (hπs : Function.Surjective π)

include hπs in
theorem card_conj_map_iotaG (H : Subgroup (M ≃ₐ[RatFunc Fq] M)) (σ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :
    Nat.card {b : Gf // b⁻¹ * π σ * b ∈ H.map (iotaG Fq hMU π hπM)} =
      Nat.card {x : M ≃ₐ[RatFunc Fq] M // x⁻¹ * resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU σ * x ∈ H} := by
  let eι := Equiv.ofBijective (iotaG Fq hMU π hπM)
    ⟨iotaG_injective Fq hMU π hπM, iotaG_surjective Fq hMU π hπM hπs⟩
  refine Nat.card_congr (eι.subtypeEquiv fun x => ?_).symm
  show _ ↔ (iotaG Fq hMU π hπM x)⁻¹ * π σ * iotaG Fq hMU π hπM x ∈ H.map (iotaG Fq hMU π hπM)
  rw [← iotaG_resPt Fq hMU π hπM σ, ← map_inv, ← map_mul, ← map_mul,
    Subgroup.mem_map_iff_mem (iotaG_injective Fq hMU π hπM)]

end GCnt

end

end RamanujanPetersson.GOS


end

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

theorem ord_fin_poly_nonneg (Q : HeightOneSpectrum (Rfin Fq (RatFunc Fq))) (a : Fq[X]) :
    0 ≤ Places.ord Q (algebraMap Fq[X] (RatFunc Fq) a) := by
  have h := ord_alg_nonneg (K := RatFunc Fq) Q (algebraMap Fq[X] (Rfin Fq (RatFunc Fq)) a)
  rwa [← IsScalarTower.algebraMap_apply] at h

/-- `ord_∞ a ≥ -k` for `deg a ≤ k`. -/
theorem ord_inf_poly_ge (P : HeightOneSpectrum (Rinf Fq (RatFunc Fq))) (k : ℕ) {a : Fq[X]} (ha : a ≠ 0)
    (hk : a.natDegree ≤ k) : -(k : ℤ) ≤ Places.ord P (algebraMap Fq[X] (RatFunc Fq) a) := by
  have hinj := IsFractionRing.injective Fq[X] (RatFunc Fq)
  have hd : (X ^ k : Fq[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have ha' : algebraMap Fq[X] (RatFunc Fq) a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  have hd' : algebraMap Fq[X] (RatFunc Fq) (X ^ k) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hd
  have hX' : algebraMap Fq[X] (RatFunc Fq) X ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  have hr : algebraMap Fq[X] (RatFunc Fq) a / algebraMap Fq[X] (RatFunc Fq) (X ^ k) ∈ Oinf Fq :=
    (mem_Oinf_iff' Fq (div_ne_zero ha' hd')).mpr (by
      rw [intDegree_div_polys Fq ha hd, natDegree_X_pow]; omega)
  have h1 := ord_alg_nonneg (K := RatFunc Fq) P (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) ⟨_, hr⟩)
  rw [← IsScalarTower.algebraMap_apply] at h1
  change 0 ≤ Places.ord P (algebraMap Fq[X] (RatFunc Fq) a / algebraMap Fq[X] (RatFunc Fq) (X ^ k)) at h1
  rw [Places.ord_div P ha' hd', map_pow, ord_pow' P hX' k, ord_X_rat] at h1
  omega

end RAT

end

end RamanujanPetersson.GOS


end


