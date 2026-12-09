-- Prove2me | Definitions.hex_b4.hex_88.Def_RPLib_FX_Lisse2D_073
-- name    : RPLib_FX_Lisse2D_073
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:36:46.959527+00:00
-- url     : https://prove2.me/theorems/b488d2a1-3d5a-50c6-9968-80f2ee2e3ff6
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 073
-- statement:
--   File 073 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
--   * `S4.Def_RP_JacLaw_Div`: S4-JacLaw, file O8d: divisors of good sections
--   * `S4.Def_RP_JacComplete_FibG`: The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)
--   * `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
--   * `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
--   * `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
--   * `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
--   * `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
--   * `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
--   * `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
--   * `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
--   * `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
--   * `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
--   * `S4.Def_RP_ThetaCube_TrOpen`: S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
--   * `S4.Def_RP_ThetaCube_TrNe`: S4-ThetaCube, file TrNe (D-C1, part 6): the open `ψ_S⁻¹ VJ` is nonempty
--   * `S4.Def_RP_Cone_Exist`: S4-PD (4), E4X part 2: existence of global characters with prescribed residues
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--   * `S4.Def_RP_Cone_TwS3`: S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data
--   * `S4.Def_RP_GOS_B_Hil`: S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension
--   * `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
--   * `S4.Def_RP_GOS_C_SWB`: S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor
--   * `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
--   * `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
--   * `S4.Def_RP_EtOrth_CntA`: S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fa.hex_1b.Def_RPLib_FX_Lisse2D_068
import Definitions.hex_ed.hex_e1.Def_RPLib_FX_Lisse2D_069
import Definitions.hex_2f.hex_f0.Def_RPLib_FX_Lisse2D_070

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 073

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S4.Def_RP_JacComplete_PlaceF`: The Jacobian (unit S4-JacComplete), part `PlaceF` (dictionary D1 for a function field `F / K(x)`)
* `S4.Def_RP_JacLaw_Div`: S4-JacLaw, file O8d: divisors of good sections
* `S4.Def_RP_JacComplete_FibG`: The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)
* `S4.Def_RP_JacComplete_SecA`: The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)
* `S4.Def_RP_JacComplete_SecB`: The Jacobian (unit S4-JacComplete), part `SecB` (sections with exact poles and a full reduced zero set)
* `S4.Def_RP_JacLaw_GenNS`: S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points
* `S4.Def_RP_JacComplete_Center`: The Jacobian (unit S4-JacComplete), part `Center` (the place of a `K`-point of a chart of `X1`)
* `S4.Def_RP_JacComplete_AJConv`: The Jacobian (unit S4-JacComplete), part `AJConv`: moving points from the chart synonym back to `F`
* `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
* `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
* `S4.Def_RP_ThetaSquare_Curve3`: Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)
* `S4.Def_RP_ThetaSquare_Curve4`: Unit S4-ThetaSquare, file Curve4: multiplicity one of `D_e` at the points of `G` (T4c, step (B))
* `S4.Def_RP_ThetaSquare_Curve6`: Unit S4-ThetaSquare, file Curve6: when a `K`-point `e` of `J` is good (T4c (D), `K`-point reduction)
* `S4.Def_RP_ThetaCube_TrOpen`: S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
* `S4.Def_RP_ThetaCube_TrNe`: S4-ThetaCube, file TrNe (D-C1, part 6): the open `ψ_S⁻¹ VJ` is nonempty
* `S4.Def_RP_Cone_Exist`: S4-PD (4), E4X part 2: existence of global characters with prescribed residues
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
* `S4.Def_RP_Cone_TwS3`: S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data
* `S4.Def_RP_GOS_B_Hil`: S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension
* `S4.Def_RP_GOS_C_PHI`: S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups
* `S4.Def_RP_GOS_C_SWB`: S4-GOS-C, part SWB: the GOS wild term at a place is `|I_Q|` times the Swan conductor
* `S4.Def_RP_EtPi1Geo_SwB`: S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`
* `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
* `S4.Def_RP_EtOrth_CntA`: S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module
-/

set_option autoImplicit false

-- ===== S3.Places_B =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 4. Function fields over `Fq`: the two rings of places -/

section FunctionFieldSetup

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-! ### Norm bridge -/

/-- Infinite part: `deg (div c)|_inf = -deg_x N(c)`. -/
theorem degS_inf {c : Rinf Fq F} (hc : c ≠ 0) :
    degS Fq (divS (Rinf Fq F) (algebraMap (Rinf Fq F) F c)) =
      -(Algebra.norm (RatFunc Fq) (algebraMap (Rinf Fq F) F c)).intDegree := by
  have hN : Algebra.norm (Oinf Fq) c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc
  have hN' : ((Algebra.norm (Oinf Fq) c : Oinf Fq) : RatFunc Fq) ≠ 0 := fun h => hN (Subtype.ext h)
  have h1 := card_quot_eq_pow Fq (S := Rinf Fq F) hc
  rw [card_quot_eq_card_quot_norm (A := Oinf Fq) c hc, card_quot_Oinf Fq hN] at h1
  have h2 := Nat.pow_right_injective (two_le_card Fq) h1
  have hle := (mem_Oinf_iff' Fq hN').mp (Algebra.norm (Oinf Fq) c).2
  rw [degS_divS_algebraMap Fq hc, ← h2, ← norm_bridge_inf]
  omega

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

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

end FunctionFieldCount

end RamanujanPetersson.Places

end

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

/-- The valuation of `F` attached to a place. -/
noncomputable def placeVal : Place K F → Valuation F ℤᵐ⁰ :=
  Sum.elim (fun P => P.valuation F) (fun Q => Q.valuation F)

@[simp] theorem placeVal_inl (P : HeightOneSpectrum (Rfin K F)) :
    placeVal (Sum.inl P : Place K F) = P.valuation F := rfl

@[simp] theorem placeVal_inr (Q : HeightOneSpectrum (Rinf K F)) :
    placeVal (Sum.inr Q : Place K F) = Q.valuation F := rfl

theorem ord_eq_neg_log (P : Place K F) (f : F) : P.ord f = -WithZero.log (placeVal P f) := by
  rcases P with P | P <;> rfl

theorem placeVal_le_one_of_isIntegral (P : Place K F) {y : F} (hy : IsIntegral K y) :
    placeVal P y ≤ 1 := by
  rcases P with P | Q
  · exact P.valuation_le_one (K := F) (⟨y, hy.tower_top⟩ : Rfin K F)
  · exact Q.valuation_le_one (K := F) (⟨y, hy.tower_top⟩ : Rinf K F)

/-- A place is trivial on the constants. -/
theorem placeVal_algebraMap (P : Place K F) {c : K} (hc : c ≠ 0) :
    placeVal P (algebraMap K F c) = 1 := by
  have h1 := placeVal_le_one_of_isIntegral P (isIntegral_algebraMap (R := K) (A := F) (x := c))
  have h2 := placeVal_le_one_of_isIntegral P (isIntegral_algebraMap (R := K) (A := F) (x := c⁻¹))
  have hne : placeVal P (algebraMap K F c) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero (algebraMap K F)).2 hc)
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 hne)] at h2
  exact le_antisymm h1 h2

theorem exists_placeVal_unif (P : Place K F) : ∃ ϖ : F, placeVal P ϖ = WithZero.exp (-1 : ℤ) := by
  rcases P with P | Q
  · exact P.valuation_exists_uniformizer F
  · exact Q.valuation_exists_uniformizer F

theorem placeVal_inl_x_le (P : HeightOneSpectrum (Rfin K F)) :
    placeVal (Sum.inl P : Place K F) (algebraMap K[X] F X) ≤ 1 :=
  P.valuation_le_one (K := F) (⟨algebraMap K[X] F X, isIntegral_algebraMap⟩ : Rfin K F)

theorem one_lt_placeVal_inr_x (Q : HeightOneSpectrum (Rinf K F)) :
    1 < placeVal (Sum.inr Q : Place K F) (algebraMap K[X] F X) := by
  have hlt : Q.valuation F (algebraMap (Rinf K F) F (algebraMap (Oinf K) (Rinf K F) (piInf K))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) Q
      (algebraMap (Oinf K) (Rinf K F) (piInf K))).2 (piInf_mem_comap Q)
  have e : algebraMap (Rinf K F) F (algebraMap (Oinf K) (Rinf K F) (piInf K)) = (algebraMap K[X] F X)⁻¹ := by
    rw [← IsScalarTower.algebraMap_apply (Oinf K) (Rinf K F) F,
      IsScalarTower.algebraMap_apply (Oinf K) (RatFunc K) F]
    show algebraMap (RatFunc K) F (1 / RatFunc.X) = _
    rw [one_div, map_inv₀, ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) F]
  rw [e, map_inv₀] at hlt
  have hX : algebraMap K[X] F X ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F, RatFunc.algebraMap_X]
    exact (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  have hx0 : Q.valuation F (algebraMap K[X] F X) ≠ 0 := (Valuation.ne_zero_iff _).2 hX
  exact (inv_lt_one₀ (zero_lt_iff.2 hx0)).1 hlt

section Range

end Range

/-- **Places are determined by their valuations.** -/
theorem placeVal_injective : Function.Injective (placeVal : Place K F → Valuation F ℤᵐ⁰) := by
  rintro (P | Q) (P' | Q') h
  · exact congrArg Sum.inl
      (HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F) (Valuation.IsEquiv.of_eq h))
  · have h1 := placeVal_inl_x_le P
    rw [h] at h1
    exact absurd h1 (not_le.2 (one_lt_placeVal_inr_x Q'))
  · have h1 := placeVal_inl_x_le P'
    rw [← h] at h1
    exact absurd h1 (not_le.2 (one_lt_placeVal_inr_x Q))
  · exact congrArg Sum.inr
      (HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F) (Valuation.IsEquiv.of_eq h))

section Equiv

end Equiv

end PlaceF

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacLaw_Div =====
section

/-!
# S4-JacLaw, file O8d: divisors of good sections

* `not_isField_Rfin`; `ptP φ`: the prime divisor `ker φ` of a point `φ` of the chart `B = Rfin K F`
  (`ptP_injective`, `exists_ptP`, `mem_ptP`).
* `Zdiv S = Σ_{φ ∈ S} [ptP φ]`: `Zdiv_inl_ptP`, `Zdiv_inr`, `Zdiv_union`, `Zdiv_nonneg`, `Zdiv_injective`.
* `cnt_ne_zero_iff`: `cnt P b ≠ 0 ↔ b ∈ P`; `apply_eq_zero_of_ord`.
* **`div_sec`**: at a good point the `N` zeros of `s = sec y` are simple, `div s = Zdiv Z(s) - Hn`;
  `div_sec'`: `div s = Zdiv (ptSet y) + Zdiv (nuF y) - Hn`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Div

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- The reduced divisor of a finite set of points. -/
noncomputable def Zdiv (S : Finset (Places.Rfin K F →ₐ[K] K)) : Places.Divisor K F :=
  ∑ φ ∈ S, Finsupp.single (Sum.inl (ptP φ)) 1

theorem Zdiv_inl_ptP (S : Finset (Places.Rfin K F →ₐ[K] K)) (φ : Places.Rfin K F →ₐ[K] K) :
    Zdiv S (Sum.inl (ptP φ)) = if φ ∈ S then 1 else 0 := by
  rw [Zdiv, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Sum.inl.injEq, ptP_injective.eq_iff]
  exact Finset.sum_ite_eq' S φ (fun _ => (1 : ℤ))

theorem Zdiv_inr (S : Finset (Places.Rfin K F →ₐ[K] K)) (P : HeightOneSpectrum (Places.Rinf K F)) :
    Zdiv S (Sum.inr P) = 0 := by
  rw [Zdiv, Finsupp.finsetSum_apply]
  simp

theorem Zdiv_union {S T : Finset (Places.Rfin K F →ₐ[K] K)} (h : Disjoint S T) :
    Zdiv (S ∪ T) = Zdiv S + Zdiv T :=
  Finset.sum_union h

theorem Zdiv_nonneg (S : Finset (Places.Rfin K F →ₐ[K] K)) : 0 ≤ Zdiv S := by
  rw [Finsupp.le_def]
  rintro (P | P)
  · obtain ⟨φ, rfl⟩ := exists_ptP P
    rw [Zdiv_inl_ptP]
    split_ifs <;> simp
  · rw [Zdiv_inr]; simp

theorem Zdiv_injective {S T : Finset (Places.Rfin K F →ₐ[K] K)} (h : Zdiv S = Zdiv T) : S = T := by
  ext φ
  have e := congrArg (fun D : Places.Divisor K F => D (Sum.inl (ptP φ))) h
  simp only [Zdiv_inl_ptP] at e
  by_cases hS : φ ∈ S <;> by_cases hT : φ ∈ T <;> simp_all

end Div

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_FibG =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `FibG` (generic fibres of a function with a simple zero or pole)

* `ord_zero'`, `ord_algebraMap_K`, `placeVal_eq_exp_of_ord`: small facts on `Place.ord`.
* `transcendental_of_ord_ne_zero`: a function with a nonzero order somewhere is transcendental over `K`.
* `exists_fib_le_one_gen`: for `h` with the `GenF` package, `h - μ` has only simple zeros for all but finitely many `μ`
  (fibres of the coordinate `h` of `GenF K F h`, `exists_fib_card` + `div_of_card`, transported by `ord_genPlace`).
* **`exists_fib_le_one`**: if `ord_P h = 1` for some place `P`, there is a finite `B ⊆ K` with
  `ord_R (h - μ) ≤ 1` at every place `R` for all `μ ∉ B`.
* **`exists_fib_le_one_of_pole`**: the same when `ord_P h = -1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial IntermediateField
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw

section FibG

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem ord_zero' (R : Place K F) : R.ord (0 : F) = 0 := by
  rw [ord_eq_neg_log]; simp

theorem ord_algebraMap_K (R : Place K F) {c : K} (hc : c ≠ 0) : R.ord (algebraMap K F c) = 0 := by
  rw [ord_eq_neg_log, placeVal_algebraMap R hc]; simp

theorem placeVal_eq_exp_of_ord {P : Place K F} {h : F} (hh0 : h ≠ 0) {n : ℤ} (hP : P.ord h = n) :
    placeVal P h = WithZero.exp (-n) := by
  rw [ord_eq_neg_log] at hP
  rw [← WithZero.exp_log ((Valuation.ne_zero_iff (placeVal P)).2 hh0), ← hP, neg_neg]

variable [IsAlgClosed K]

theorem transcendental_of_ord_ne_zero {h : F} {P : Place K F} (hP : P.ord h ≠ 0) : Transcendental K h := by
  intro halg
  have hint : IsIntegral K h := halg.isIntegral
  have hdeg : (minpoly K h).natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint))
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (minpoly.natDegree_eq_one_iff.1 hdeg)
  subst hc
  apply hP
  by_cases hc0 : c = 0
  · rw [hc0, map_zero, ord_zero']
  · exact ord_algebraMap_K P hc0

section Gen

variable (h : F) [Fact (Transcendental K h)] [FiniteDimensional K⟮h⟯ F] [Algebra.IsSeparable K⟮h⟯ F]

theorem Zdiv_le_one {G : Type*} [Field G] [Algebra K G] [Algebra K[X] G] [Algebra (RatFunc K) G]
    [IsScalarTower K[X] (RatFunc K) G] [IsScalarTower K K[X] G] [FunctionField K G]
    [Algebra.IsSeparable (RatFunc K) G] (Z : Finset (Rfin K G →ₐ[K] K)) (R : Place K G) : Zdiv Z R ≤ 1 := by
  rcases R with P | P
  · obtain ⟨φ, rfl⟩ := exists_ptP P
    rw [Zdiv_inl_ptP]
    split_ifs <;> omega
  · rw [Zdiv_inr]; omega

end Gen

end FibG

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_SecA =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `SecA` (a function with only simple zeros through a given point)

* `ord_add_eq_of_lt'`: strict ultrametric equality for `Place.ord`.
* `cnt_eq_ord`: `cnt` at `ptP φ` is the order of `incB`.
* `exists_cnt_eq_one`: a uniformizer at a closed point; `finite_zero`: finitely many zeros.
* `exists_avoid`: prime avoidance: an element vanishing at `φ0` but at no point of a finite `S ∌ φ0`.
* **`exists_simple`**: for every closed point `φ0` of `Rfin` there is `g ≠ 0` with `φ0 g = 0` and only simple
  zeros (`g = t + μ (t·t + w·w·w)`, `t` a uniformizer at `φ0`, `w` vanishing at `φ0` but not at the other zeros of `t`,
  `μ` generic for the fibres of `(t·t + w·w·w)/t`, which has a simple zero at `φ0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw

section SecA

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem ord_add_eq_of_lt' (R : Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (h : R.ord f < R.ord g) :
    R.ord (f + g) = R.ord f := by
  have hvf : placeVal R f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
  have hvg : placeVal R g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [ord_eq_neg_log, ord_eq_neg_log] at h
  have hlt : placeVal R g < placeVal R f := (WithZero.log_lt_log hvg hvf).1 (by omega)
  rw [ord_eq_neg_log, ord_eq_neg_log, Valuation.map_add_eq_of_lt_left _ hlt]

end SecA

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

theorem ord_inr_x_sub (Q : HeightOneSpectrum (Rinf K F)) (c : K) :
    Places.ord Q (algebraMap K[X] F X - algebraMap K F c) ≤ -1 := by
  have hx := one_lt_placeVal_inr_x (K := K) (F := F) Q
  have hc : placeVal (Sum.inr Q : Place K F) (algebraMap K F c) < placeVal (Sum.inr Q : Place K F) (algebraMap K[X] F X) := by
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact lt_trans zero_lt_one hx
    · rw [placeVal_algebraMap _ hc0]; exact hx
  have e := Valuation.map_sub_eq_of_lt_left (placeVal (Sum.inr Q : Place K F)) hc
  have hx0 : placeVal (Sum.inr Q : Place K F) (algebraMap K[X] F X) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hlog : (0 : ℤ) < WithZero.log (placeVal (Sum.inr Q : Place K F) (algebraMap K[X] F X)) := by
    have := (WithZero.log_lt_log one_ne_zero hx0).2 hx
    rwa [WithZero.log_one] at this
  have h := ord_eq_neg_log (Sum.inr Q : Place K F) (algebraMap K[X] F X - algebraMap K F c)
  change Places.ord Q _ = _ at h
  rw [e] at h
  omega

end SecB

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacLaw_GenNS =====
section

/-!
# S4-JacLaw, file O9e (G4 GenNS): nonspecial sets of points

Pure Riemann-Roch on `L(D) = LFK K F D` (no chart algebra):
* `LFK_inf`: `L(D1 ⊓ D2) = L(D1) ⊓ L(D2)`; `ellFK_mono`; `ellFK_step`:
  `ℓ(D + P) + ℓ(D') ≤ ℓ(D' + P) + ℓ(D)` for `D ≤ D'`, `D'(P) = D(P)`.
* `Zdiv_empty`, `Zdiv_insert`, `deg_Zdiv` (`deg (Zdiv S) = #S`); `one_mem_LFK`; `const_of_ellFK_eq_one`.
* the greedy step `exists_add_nonspecial`, `exists_nonspecial_card`;
* `IsNS C` (every `f ∈ L(Zdiv C)` is a constant, the `hC` input of `hrank_of_const`);
  **`exists_nonspecial_avoid`**: a pool `T` with `2g + #X ≤ #T + 1` contains a nonspecial `g`-set disjoint from `X`;
  **`exists_four_nonspecial`**: a pool with `5g ≤ #T + 1` contains four pairwise disjoint nonspecial `g`-sets.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section GenNS

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

theorem Zdiv_empty : Zdiv (∅ : Finset (Places.Rfin K F →ₐ[K] K)) = 0 := Finset.sum_empty

theorem Zdiv_insert {S : Finset (Places.Rfin K F →ₐ[K] K)} {φ : Places.Rfin K F →ₐ[K] K} (h : φ ∉ S) :
    Zdiv (insert φ S) = Zdiv S + Finsupp.single (Sum.inl (ptP φ)) 1 := by
  unfold Zdiv
  rw [Finset.sum_insert h, add_comm]

end GenNS

end RamanujanPetersson.JacLaw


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

/-- The place `R` is the center of the `K`-point `ψ` of the chart ring `B_A`. -/
def IsCenter (R : Place K F) {A : Finset K} (ψ : chartRing (algebraMap K[X] F X) A →ₐ[K] K) : Prop :=
  (∀ y : chartRing (algebraMap K[X] F X) A, placeVal R (y : F) ≤ 1) ∧
    ∀ y : chartRing (algebraMap K[X] F X) A, placeVal R (y : F) < 1 ↔ ψ y = 0

theorem isCenter_restrict {R : Place K F} {A A' : Finset K} (h : A ⊆ A')
    (ψ : chartRing (algebraMap K[X] F X) A' →ₐ[K] K) (hR : IsCenter R ψ) :
    IsCenter R (ψ.comp (Subalgebra.inclusion (chartRing_mono _ h))) := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · have h1 := hR.1 (Subalgebra.inclusion (chartRing_mono _ h) y)
    rwa [Subalgebra.coe_inclusion] at h1
  · have h1 := hR.2 (Subalgebra.inclusion (chartRing_mono _ h) y)
    rwa [Subalgebra.coe_inclusion, ← AlgHom.comp_apply] at h1

theorem isCenter_extend [DecidableEq K] {R : Place K F} {A A' : Finset K} (h : A ⊆ A') {c0 : K} (hc0 : c0 ∈ A)
    (ψ : chartRing (algebraMap K[X] F X) A' →ₐ[K] K)
    (hR : IsCenter R (ψ.comp (Subalgebra.inclusion (chartRing_mono _ h)))) : IsCenter R ψ := by
  have hx := transcendental_xF K F
  have hR2 : ∀ y : chartRing (algebraMap K[X] F X) A, placeVal R (y : F) < 1 ↔
      ψ (Subalgebra.inclusion (chartRing_mono _ h) y) = 0 := fun y => by
    rw [hR.2 y, AlgHom.comp_apply]
  have hwA : wt (algebraMap K[X] F X) c0 (A' \ A) ∈ chartRing (algebraMap K[X] F X) A := JacSym.wt_mem_chartRing hx hc0 _
  have hwinv : (wt (algebraMap K[X] F X) c0 (A' \ A))⁻¹ ∈ chartRing (algebraMap K[X] F X) A' :=
    JacSym.wt_inv_mem_chartRing hx Finset.sdiff_subset c0
  have hψw : ψ (Subalgebra.inclusion (chartRing_mono _ h) ⟨_, hwA⟩) ≠ 0 := by
    intro h0
    have e1 : Subalgebra.inclusion (chartRing_mono _ h) ⟨_, hwA⟩ * ⟨_, hwinv⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ (JacSym.wt_ne_zero hx c0 _))
    have e2 := congrArg ψ e1
    rw [map_mul, h0, zero_mul, map_one] at e2
    exact zero_ne_one e2
  have hvw : placeVal R (wt (algebraMap K[X] F X) c0 (A' \ A)) = 1 :=
    le_antisymm (hR.1 ⟨_, hwA⟩) (not_lt.1 fun hlt => hψw ((hR2 ⟨_, hwA⟩).1 hlt))
  have e1 : ∀ (n : ℕ) (y : F), placeVal R (wt (algebraMap K[X] F X) c0 (A' \ A) ^ n * y) = placeVal R y := fun n y => by
    rw [map_mul, map_pow, hvw, one_pow, one_mul]
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨n, hn⟩ := JacSym.exists_pow_mul_mem_chartRing hx hc0 y.2
    have h1 : placeVal R (wt (algebraMap K[X] F X) c0 (A' \ A) ^ n * y) ≤ 1 := hR.1 ⟨_, hn⟩
    rwa [e1] at h1
  · obtain ⟨n, hn⟩ := JacSym.exists_pow_mul_mem_chartRing hx hc0 y.2
    have h1 : placeVal R (wt (algebraMap K[X] F X) c0 (A' \ A) ^ n * y) < 1 ↔
        ψ (Subalgebra.inclusion (chartRing_mono _ h) ⟨_, hn⟩) = 0 := hR2 ⟨_, hn⟩
    have e2 : Subalgebra.inclusion (chartRing_mono _ h) (⟨_, hn⟩ : chartRing (algebraMap K[X] F X) A) =
        (Subalgebra.inclusion (chartRing_mono _ h) ⟨_, hwA⟩) ^ n * y := Subtype.ext (by simp)
    rw [e1, e2, map_mul, map_pow] at h1
    rw [h1, mul_eq_zero, or_iff_right (pow_ne_zero n hψw)]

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

variable (c0 : K)

variable [IsAlgClosed K]

theorem placeVal_ptP_eq_one (φ : Rfin K F →ₐ[K] K) {w : Rfin K F} (hw : φ w ≠ 0) :
    placeVal (Sum.inl (ptP φ) : Place K F) (algebraMap (Rfin K F) F w) = 1 := by
  rw [placeVal_inl]
  refine le_antisymm (HeightOneSpectrum.valuation_le_one (K := F) _ _) (not_lt.1 fun h => hw ?_)
  exact mem_ptP.1 ((HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) _ _).1 h)

theorem placeVal_uc_eq_one (φ : Rfin K F →ₐ[K] K) (hφ : φ (algebraMap K[X] (Rfin K F) (X - C c0)) ≠ 0) :
    placeVal (Sum.inl (ptP φ) : Place K F) (uc (algebraMap K[X] F X) c0) = 1 := by
  rw [uc, map_inv₀, sub_eq_algebraMap, placeVal_ptP_eq_one φ hφ, inv_one]

open Classical in
theorem Zdiv_apply_eq {G : Type u} [Field G] [Algebra K G] [Algebra K[X] G] [Algebra (RatFunc K) G]
    [IsScalarTower K[X] (RatFunc K) G] [IsScalarTower K K[X] G] [FunctionField K G]
    [Algebra.IsSeparable (RatFunc K) G] (S : Finset (Rfin K G →ₐ[K] K)) (P : Place K G) :
    Zdiv S P = if ∃ φ ∈ S, P = Sum.inl (ptP φ) then 1 else 0 := by
  rcases P with P | Q
  · obtain ⟨φ, rfl⟩ := exists_ptP P
    rw [Zdiv_inl_ptP]
    refine if_congr ⟨fun h => ⟨φ, h, rfl⟩, fun ⟨φ2, h2, he⟩ => ?_⟩ rfl rfl
    rwa [ptP_injective (Sum.inl_injective he)]
  · rw [Zdiv_inr, if_neg]
    rintro ⟨φ, -, h⟩
    exact Sum.inl_ne_inr h.symm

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

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F} {g : ℕ}

/-- Local directedness of the chart diagram, on prime spectra. -/
theorem exists_prime_glue [DecidableEq k] (hx : Transcendental k x) {K I J : Finset k} (hK : K.Nonempty)
    (hKI : K ⊆ I) (hKJ : K ⊆ J) (p : PrimeSpectrum (SymRing k (chartRing x I) g))
    (p' : PrimeSpectrum (SymRing k (chartRing x J) g))
    (h : PrimeSpectrum.comap (chartMap x g hKI).toRingHom p = PrimeSpectrum.comap (chartMap x g hKJ).toRingHom p') :
    ∃ P : PrimeSpectrum (SymRing k (chartRing x (I ∪ J)) g),
      PrimeSpectrum.comap (chartMap x g (Finset.subset_union_left : I ⊆ I ∪ J)).toRingHom P = p ∧
      PrimeSpectrum.comap (chartMap x g (Finset.subset_union_right : J ⊆ I ∪ J)).toRingHom P = p' := by
  obtain ⟨c0, hc0⟩ := hK
  have hKL : K ⊆ I ∪ J := hKI.trans Finset.subset_union_left
  set q := PrimeSpectrum.comap (chartMap x g hKI).toRingHom p with hq
  have hI := mem_basicOpen_of_comap (g := g) (A := K) (A' := I) hx hKI hc0 p
  have hJ := mem_basicOpen_of_comap (g := g) (A := K) (A' := J) hx hKJ hc0 p'
  rw [← h] at hJ
  have hprod : (⟨wt x c0 (I \ K), wt_mem_chartRing hx hc0 _⟩ : chartRing x K) *
      ⟨wt x c0 (J \ K), wt_mem_chartRing hx hc0 _⟩ = ⟨wt x c0 ((I ∪ J) \ K), wt_mem_chartRing hx hc0 _⟩ *
      ⟨wt x c0 ((I \ K) ∩ (J \ K)), wt_mem_chartRing hx hc0 _⟩ := by
    apply Subtype.ext
    change wt x c0 (I \ K) * wt x c0 (J \ K) = wt x c0 ((I ∪ J) \ K) * wt x c0 ((I \ K) ∩ (J \ K))
    rw [Finset.union_sdiff_distrib, wt, wt, wt, wt, Finset.prod_union_inter]
  have hL : normS k (g := g) (⟨wt x c0 ((I ∪ J) \ K), wt_mem_chartRing hx hc0 _⟩ : chartRing x K) ∉ q.asIdeal := by
    intro hmem
    have := q.asIdeal.mul_mem_right
      (normS k (g := g) (⟨wt x c0 ((I \ K) ∩ (J \ K)), wt_mem_chartRing hx hc0 _⟩ : chartRing x K)) hmem
    rw [← normS_mul, ← hprod, normS_mul] at this
    rcases q.isPrime.mem_or_mem this with h1 | h1
    · exact hI h1
    · exact hJ h1
  obtain ⟨P, hP⟩ : q ∈ Set.range (PrimeSpectrum.comap (chartMap x g hKL).toRingHom) := by
    letI := (chartMap x g hKL).toRingHom.toAlgebra
    haveI := isLocalization_chartMap (g := g) hx hKL hc0
    change q ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (SymRing k (chartRing x K) g) (SymRing k (chartRing x (I ∪ J)) g)))
    rw [PrimeSpectrum.localization_away_comap_range (SymRing k (chartRing x (I ∪ J)) g)
      (normS k (g := g) (⟨wt x c0 ((I ∪ J) \ K), wt_mem_chartRing hx hc0 _⟩ : chartRing x K)), SetLike.mem_coe,
      PrimeSpectrum.mem_basicOpen]
    exact hL
  have hinjI : Function.Injective (PrimeSpectrum.comap (chartMap x g hKI).toRingHom) := by
    letI := (chartMap x g hKI).toRingHom.toAlgebra
    haveI := isLocalization_chartMap (g := g) hx hKI hc0
    exact PrimeSpectrum.localization_comap_injective (SymRing k (chartRing x I) g)
      (Submonoid.powers (normS k (g := g) (⟨wt x c0 (I \ K), wt_mem_chartRing hx hc0 _⟩ : chartRing x K)))
  have hinjJ : Function.Injective (PrimeSpectrum.comap (chartMap x g hKJ).toRingHom) := by
    letI := (chartMap x g hKJ).toRingHom.toAlgebra
    haveI := isLocalization_chartMap (g := g) hx hKJ hc0
    exact PrimeSpectrum.localization_comap_injective (SymRing k (chartRing x J) g)
      (Submonoid.powers (normS k (g := g) (⟨wt x c0 (J \ K), wt_mem_chartRing hx hc0 _⟩ : chartRing x K)))
  refine ⟨P, hinjI ?_, hinjJ ?_⟩
  · rw [← PrimeSpectrum.comap_comp_apply]
    change PrimeSpectrum.comap ((chartMap x g (Finset.subset_union_left : I ⊆ I ∪ J)).comp
      (chartMap x g hKI)).toRingHom P = _
    rw [chartMap_trans]
    exact hP
  · rw [← PrimeSpectrum.comap_comp_apply]
    change PrimeSpectrum.comap ((chartMap x g (Finset.subset_union_right : J ⊆ I ∪ J)).comp
      (chartMap x g hKJ)).toRingHom P = _
    rw [chartMap_trans, ← h]
    exact hP

end GlueAlg

section GlueScheme

universe u

end GlueScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_ThetaSquare_PlusJ =====
section

/-!
# Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula

For `g` points `a_i` of `Rfin` and a slot `i0`, `plusR = plusMap inclR a i0 : Sym^g Rfin → R1`; with `h = plusR(u0)`
and `R2 = R1[1/h]` it induces **`lawMapPlus : LawRing → R2`**, whose `K`-points have class
`[P] + [E] - [Θ]` (`psiJ_lawMapPlus`), `P` the point of `Rfin` under `x`, `E = Σ_{i ≠ i0} a_i` (`plusE`).
Also: the center of a `K`-point `y` of `R1` restricted to `B_{c0}` is the finite place of `y|Rfin` (`isCenter_R1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.RR

universe u

section PlusJ

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

theorem placeVal_inl_coe (P : HeightOneSpectrum (Rfin K F)) (w : Rfin K F) :
    placeVal (Sum.inl P : Place K F) (w : F) = P.valuation F (algebraMap (Rfin K F) F w) := rfl

end PlusJ

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaSquare_Curve3 =====
section

/-!
# Unit S4-ThetaSquare, file Curve3: Abel for one point and the plus chart through a `K`-point (T4c, part 3)

* `div_pow_of_div`, `le_ell_single`: if `div f = [Q'] - [Q]` with `Q ≠ Q'` then `ℓ(n[Q]) ≥ n + 1` for all `n`;
* **`eq_of_clsK_single`** (Abel for one point, `g ≥ 1`): `[Q] ~ [Q'] ⇒ Q = Q'`; `ajK_injective`;
* `kPl_kptO_plusX`: the place of the plus-curve point at `x` is `ptR2 x`; `kPl_chart`: the place of a chart point;
* **`exists_chart0`**: every `K`-point `q` of `X1` lies in a chart `{c0}`, at a point centered at `kPl q`;
  `xcR_ne_of_isCenter`: then `x - c0` does not vanish at that place;
* **`eq_iota2`**: if `ptR2 x` is the place of `q` (chart `{c0}` from `exists_chart0`), then `q = ι2 (kpt x)`.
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

section Abel

end Abel

section Geom

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- In the chart `{c0}` through a place `P`, `x - c0` does not vanish at `P`. -/
theorem xcR_ne_of_isCenter (c0 : K) {φ : Rfin K F →ₐ[K] K} {θ : Bc F c0 →ₐ[K] K}
    (h : IsCenter (Sum.inl (ptP φ) : Place K F) θ) : φ (xcR F c0) ≠ 0 := by
  intro h0
  have h1 := h.1 (uc0 F c0)
  rw [placeVal_inl] at h1
  have h2 : (ptP φ).valuation F (algebraMap (Rfin K F) F (xcR F c0)) < 1 := by
    rw [HeightOneSpectrum.valuation_lt_one_iff_mem (K := F), mem_ptP]
    exact h0
  have e : ((uc0 F c0 : Bc F c0) : F) * algebraMap (Rfin K F) F (xcR F c0) = 1 := by
    change (algebraMap K[X] F X - algebraMap K F c0)⁻¹ * ((xcR F c0 : Rfin K F) : F) = 1
    rw [coe_xcR]
    exact inv_mul_cancel₀ (sub_ne_zero_of_tr (transcendental_xF K F) c0)
  have h3 := congrArg ((ptP φ).valuation F) e
  rw [map_mul, map_one] at h3
  have h4 : (ptP φ).valuation F ((uc0 F c0 : Bc F c0) : F) *
      (ptP φ).valuation F (algebraMap (Rfin K F) F (xcR F c0)) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  rw [h3] at h4
  exact lt_irrefl _ h4

end Geom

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

theorem exists_of_Zdiv_pos {S : Finset (Rfin K F →ₐ[K] K)} {v : Place K F} (h : 1 ≤ Zdiv S v) :
    ∃ φ ∈ S, v = Sum.inl (ptP φ) := by
  rcases v with P | P
  · obtain ⟨φ, rfl⟩ := exists_ptP P
    rw [Zdiv_inl_ptP] at h
    by_cases hφ : φ ∈ S
    · exact ⟨φ, hφ, rfl⟩
    · rw [if_neg hφ] at h
      omega
  · rw [Zdiv_inr] at h
    omega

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

theorem Zdiv_le_one (S : Finset (Rfin K F →ₐ[K] K)) (v : Place K F) : Zdiv S v ≤ 1 := by
  rcases v with P | P
  · obtain ⟨φ, rfl⟩ := exists_ptP P
    rw [Zdiv_inl_ptP]
    split_ifs <;> omega
  · rw [Zdiv_inr]
    omega

end Curve6

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_ThetaCube_TrOpen =====
section

/-!
# S4-ThetaCube, file TrOpen (D-C1, part 5): the open where the block trace identity is checked
* `jacPic_psiS`, `cls_psiS`: the class of `p ≫ ψ_S` is `[Σ_{k ∈ blk} p_k] - #blk [P0]`;
* `ell_one_of_cls`: off `W`, a degree-`g` divisor in the class `[e] + g[P0]` has `ℓ = 1`;
* `blocks_of_Zdiv`: `Zdiv T = Σ_{k ∈ s} [v k]` with `#s = #T` makes `v` a bijection onto the points of `T`;
* `VJ P0 d := {x | x d⁻¹ ∈ jX0 (X0)} \ W` (open), `exists_yR_of_mem_VJ`;
* **`hH_of_mem`**: hypothesis (H) of `trPP` at every `K`-point of `ψ_S⁻¹ VJ` (`#blk = g`, `[d] = [Θ] - g[P0]`);
* **`trPP_open`**: the block trace identity once `ψ_S⁻¹ VJ` is nonempty.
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

section TrOpen

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

open Classical in
/-- `Zdiv T = Σ_{k ∈ s} [v k]` with `#s = #T`: each `v k` is a point `ptP (a k)`, `a` injective on `s`, `s.image a = T`. -/
theorem blocks_of_Zdiv {I : Type*} (s : Finset I) (v : I → Place K F) (T : Finset (Places.Rfin K F →ₐ[K] K))
    (hT : T.Nonempty) (h : Zdiv T = ∑ k ∈ s, Finsupp.single (v k) (1 : ℤ)) (hc : s.card = T.card) :
    ∃ a : I → (Places.Rfin K F →ₐ[K] K), (∀ k ∈ s, v k = Sum.inl (ptP (a k))) ∧ Set.InjOn a s ∧
      s.image a = T := by
  have hval : ∀ w, Zdiv T w = ∑ k ∈ s, (Finsupp.single (v k) (1 : ℤ)) w := fun w => by
    rw [h, Finsupp.finsetSum_apply]
  have hnn : ∀ (j : I) (w : Place K F), 0 ≤ (Finsupp.single (v j) (1 : ℤ)) w := fun j w => by
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  have hge : ∀ k ∈ s, 1 ≤ Zdiv T (v k) := fun k hk => by
    rw [hval]
    calc (1 : ℤ) = Finsupp.single (v k) (1 : ℤ) (v k) := Finsupp.single_eq_same.symm
      _ ≤ ∑ j ∈ s, Finsupp.single (v j) (1 : ℤ) (v k) :=
        Finset.single_le_sum (f := fun j => Finsupp.single (v j) (1 : ℤ) (v k)) (fun j _ => hnn j _) hk
  have hle : ∀ w, Zdiv T w ≤ 1 := by
    rintro (P | P)
    · obtain ⟨φ, rfl⟩ := exists_ptP P
      rw [Zdiv_inl_ptP]
      split_ifs <;> norm_num
    · rw [Zdiv_inr]
      norm_num
  have hpos : ∀ w : Place K F, 1 ≤ Zdiv T w → ∃ φ, φ ∈ T ∧ w = Sum.inl (ptP φ) := by
    rintro (P | P) h1
    · obtain ⟨φ, rfl⟩ := exists_ptP P
      rw [Zdiv_inl_ptP] at h1
      refine ⟨φ, ?_, rfl⟩
      by_contra hφ
      rw [if_neg hφ] at h1
      omega
    · rw [Zdiv_inr] at h1
      omega
  have hex : ∀ k ∈ s, ∃ φ, φ ∈ T ∧ v k = Sum.inl (ptP φ) := fun k hk => hpos _ (hge k hk)
  let a : I → (Places.Rfin K F →ₐ[K] K) := fun k => if hk : k ∈ s then (hex k hk).choose else hT.choose
  have ha : ∀ k ∈ s, a k ∈ T ∧ v k = Sum.inl (ptP (a k)) := fun k hk => by
    have e : a k = (hex k hk).choose := dif_pos hk
    rw [e]
    exact (hex k hk).choose_spec
  have hinj : Set.InjOn a s := by
    intro k hk k' hk' hkk
    by_contra hne
    have hv : v k' = v k := by rw [(ha k' hk').2, (ha k hk).2, hkk]
    have h2 : (2 : ℤ) ≤ Zdiv T (v k) := by
      rw [hval]
      have hsub : ({k, k'} : Finset I) ⊆ s := Finset.insert_subset hk (Finset.singleton_subset_iff.mpr hk')
      calc (2 : ℤ) = ∑ j ∈ ({k, k'} : Finset I), Finsupp.single (v j) (1 : ℤ) (v k) := by
            rw [Finset.sum_pair hne, hv, Finsupp.single_eq_same, one_add_one_eq_two]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j _)
    have := hle (v k)
    omega
  refine ⟨a, fun k hk => (ha k hk).2, hinj, Finset.eq_of_subset_of_card_le (fun φ hφ => ?_) ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hφ
    exact (ha k hk).1
  · exact ((Finset.card_image_of_injOn hinj).trans hc).symm.le

end TrOpen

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

open Classical in
/-- A map `a` with `Σ_{k ∈ s} [a k] = Zdiv T` when `#s = #T` (a bijection `s ≃ T`). -/
theorem exists_blocks {I : Type*} (s : Finset I) (T : Finset (Places.Rfin K F →ₐ[K] K)) (hT : T.Nonempty)
    (hc : s.card = T.card) :
    ∃ a : I → (Places.Rfin K F →ₐ[K] K),
      ∑ k ∈ s, Finsupp.single (Sum.inl (ptP (a k)) : Place K F) (1 : ℤ) = Zdiv T := by
  let e : {x // x ∈ s} ≃ {x // x ∈ T} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc])
  refine ⟨fun k => if hk : k ∈ s then (e ⟨k, hk⟩).1 else hT.choose, ?_⟩
  rw [Zdiv, ← Finset.sum_coe_sort s, ← Finset.sum_coe_sort T, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (fun φ => Finsupp.single (Sum.inl (ptP φ) : Place K F) (1 : ℤ)) (dif_pos k.2)

end TrNe

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_Cone_Exist =====
section

/-!
# S4-PD (4), E4X part 2: existence of global characters with prescribed residues

S3 setting (`F / 𝔽_q`, chart `(Rfin, F, Rinf)`), a finite level `M ≤ K_U`, representatives `Q t` of the
`Γ_H := π₁^geo ∩ Gal(K_U/M)`-orbits of boundary primes and generators `τ t` of their inertia groups `J t`,
normalised at the constant levels `M ⊔ K(𝔽_{p^(e k)})`, `k₀ ∣ k` (output of `exists_norm_tau_sum`).

* `bij_reps`: at a level with exact boundary residue degrees, the places under the representatives are all the
  boundary places, each once.
* `exists_kchar_of_sum_zero` (**existence**, converse of the global residue theorem): under `PicDivX`, for every
  `c : T → ℤ/N` with `Σ_t c t = 0` there is a locally constant hom `χ : Γ_H → ℤ/N` with `χ(τ t) = c t`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a CdOne TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)
variable (hζc : ∀ a, 0 < a → ∃ z : maxUnram (Places.Rfin Fq F) F, IsPrimitiveRoot z ((p ^ e) ^ a - 1))

include hq he hζc in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- At a level `L ⊇ F(𝔽_{q^m})` whose boundary residue fields have `q^m` elements, the places `v t` under the orbit
representatives `Q t` form a bijection onto the boundary places of `L`. -/
theorem bij_reps {L : IntermediateField F (AlgebraicClosure F)} (hLU : L ≤ maxUnram (Places.Rfin Fq F) F)
    [FiniteDimensional F L] [IsDedekindDomain (integralClosure (Places.Rinf Fq F) L)]
    {m : ℕ} (hm : 0 < m) (hC : constLevel F p (e * m) ≤ L)
    (hdi : ∀ w : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) L),
      Nat.card (integralClosure (Places.Rinf Fq F) L ⧸ w.asIdeal) = Fintype.card Fq ^ m)
    {T : Type} (Qt : T → Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F)))
    (hQt : ∀ t, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) (Qt t))
    (hcover : ∀ Q, IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q → ∃ t,
      ∃ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
        g ∈ (IntermediateField.restrict hLU).fixingSubgroup ∧ Q = g • Qt t)
    (hdisj : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (Fintype.card Fq),
      g ∈ (IntermediateField.restrict hLU).fixingSubgroup → Qt t' = g • Qt t → t = t')
    (v : T → HeightOneSpectrum (integralClosure (Places.Rinf Fq F) L))
    (hv : ∀ t, (v t).asIdeal = (Qt t).comap (inclU (Places.Rinf Fq F) hLU)) :
    Function.Bijective v := by
  have := hasFiniteQuotients_of_finiteQuot (S := Places.Rinf Fq F)
  have hres : ∀ w : Ideal (integralClosure (Places.Rinf Fq F) L), w.IsPrime → w ≠ ⊥ →
      ∀ y : integralClosure (Places.Rinf Fq F) L, y ^ (p ^ (e * m)) - y ∈ w := by
    intro w hw hw0 y
    obtain ⟨w', rfl⟩ : ∃ w' : HeightOneSpectrum (integralClosure (Places.Rinf Fq F) L), w'.asIdeal = w :=
      ⟨⟨w, hw, hw0⟩, rfl⟩
    have h1 := hdi w'
    have : w'.asIdeal.IsMaximal := w'.isMaximal
    have : Finite (integralClosure (Places.Rinf Fq F) L ⧸ w'.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [h1]; exact pow_ne_zero _ Fintype.card_ne_zero)
    have h2 := pow_card_pow_sub_mem w'.asIdeal 1 y
    rw [h1, pow_one, hq, ← pow_mul] at h2
    exact h2
  have hk : 0 < e * m := Nat.mul_pos he hm
  have hdisj' : ∀ t t', ∀ g ∈ pi1geo (Places.Rfin Fq F) F (p ^ e),
      g ∈ (IntermediateField.restrict hLU).fixingSubgroup → Qt t' = g • Qt t → t = t' := by
    rw [← hq]; exact hdisj
  refine ⟨fun t t' h => ?_, fun w => ?_⟩
  · apply eq_of_comap_eq_reps he hζc (fun Q hQ => good_inf hq Q hQ) hLU hk hC hres Qt hQt hdisj'
    exact (hv t).symm.trans ((congrArg HeightOneSpectrum.asIdeal h).trans (hv t'))
  · obtain ⟨t, ht⟩ := exists_rep_comap_eq hLU Qt hcover w.asIdeal (hwP := w.isPrime) w.ne_bot
    exact ⟨t, HeightOneSpectrum.ext ((hv t).trans ht)⟩

end

end Residue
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

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
/-- On `K`: an element of `π₁^geo` stabilising a boundary prime lies in its inertia. -/
theorem stab_mem_inertia_K (Q : Ideal (proChart (Rfin Fq K) K (Rinf Fq K)))
    (hQ : IsBdryPrime (Rfin Fq K) K (Rinf Fq K) Q) (σ : Pi1 (Rfin Fq K) K)
    (hσ : σ ∈ pi1geo (Rfin Fq K) K (Fintype.card Fq)) (hfix : σ • Q = Q) :
    σ ∈ Ideal.inertia (α := proChart (Rfin Fq K) K (Rinf Fq K)) (Pi1 (Rfin Fq K) K) Q := by
  have := hQ.1
  obtain ⟨hfin, hcard⟩ := good_inf hq Q hQ
  have := hfin
  rw [hq] at hσ
  exact Residue.stab_mem_inertia (p := p) he (exists_zeta_level (Fq := Fq) (F := K) he) hcard hσ hfix

end ShapE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Cone_TwS3 =====
section

/-!
# S4-PD (4), arithmetic twist part C: the twist clause of the S3 residue data

* `twist_jt` (chart-generic): the local twist `χ (φ σ φ⁻¹) = q • χ σ` on `J = I(Q) ∩ ker π` for `φ • Q = Q`.
* `twist_loc_S3`: the same in the S3 chart for a Frobenius lift `φ` (`q = |𝔽_q|`), level data discharged.
* `tw_core`: for the normalised generators `τ` of `exists_norm_tau_fin`, `g⁻¹` a Frobenius lift with
  `P u = g⁻¹ • P s`: `χ (g⁻¹ τ_s g) = q • χ τ_u` (local twist if `u = s`, global normalisation otherwise).
* **`exists_resDat_tw`**: `exists_resDat` together with this twist clause.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a TameInertia IsDedekindDomain Polynomial
open scoped Pointwise

section Gen

end Gen

section S3

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {p e : ℕ} [Fact p.Prime] [CharP F p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option maxHeartbeats 1600000 in
/-- **Local twist in the S3 chart**: a Frobenius lift `φ` stabilising the boundary prime `Q` acts on every locally
constant homomorphism `χ : I(Q) ∩ ker π → M` (`N M = 0`) by `χ (φ σ φ⁻¹) = q • χ σ`. -/
theorem twist_loc_S3 {N : ℕ} [NeZero N] (hNF : (N : F) ≠ 0) {Gf : Type} [Group Gf] [Finite Gf]
    (π : Pi1 (Places.Rfin Fq F) F →* Gf) {Q : Ideal (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))}
    (hQ : IsBdryPrime (Places.Rfin Fq F) F (Places.Rinf Fq F) Q) (φ : Pi1 (Places.Rfin Fq F) F)
    (hφF : IsFrobLift (Places.Rfin Fq F) F (Fintype.card Fq) φ) (hφQ : φ • Q = Q)
    {Mo : Type*} [AddCommGroup Mo] (hMo : ∀ m : Mo, N • m = 0) (χ : Jt π Q → Mo)
    (hχc : IsLocallyConstant χ) (hχ : ∀ a b, χ (a * b) = χ a + χ b) (σ : Pi1 (Places.Rfin Fq F) F)
    (hσ : σ ∈ Jt π Q) (hσ' : φ * σ * φ⁻¹ ∈ Jt π Q) :
    χ ⟨φ * σ * φ⁻¹, hσ'⟩ = Fintype.card Fq • χ ⟨σ, hσ⟩ := by
  have hp : p.Prime := Fact.out
  have hc0 : Nat.card Gf ≠ 0 := Nat.card_pos.ne'
  obtain ⟨d, hd_def⟩ : ∃ d, d = Nat.card Gf / p ^ Nat.factorization (Nat.card Gf) p := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd_def]
    exact Nat.ordCompl_pos p hc0
  have hdF : (d : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p, hd_def]
    exact Nat.not_dvd_ordCompl hp hc0
  have hpd : p ^ Nat.factorization (Nat.card Gf) p * d = Nat.card Gf := by
    rw [hd_def]
    exact Nat.ordProj_mul_ordCompl_eq_self (Nat.card Gf) p
  have hNd : ((N * d : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hNF hdF
  have : NeZero (N * d) := ⟨Nat.mul_ne_zero (NeZero.ne N) hd0.ne'⟩
  have : NeZero d := ⟨hd0.ne'⟩
  obtain ⟨ζd, hζd, hζc⟩ := Kummer.exists_zeta (Places.Rfin Fq F) F p he (N * d) hNd
  have hne : Q.comap (algebraMap (Places.Rinf Fq F)
      (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))) ≠ ⊥ := by
    have := hQ.1
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ.2
    exact Ideal.comap_ne_bot_of_integral_mem hz0 hz (Algebra.IsIntegral.isIntegral z)
  obtain ⟨x, hx⟩ : ∃ x : HeightOneSpectrum (Places.Rinf Fq F), x.asIdeal =
      Q.comap (algebraMap (Places.Rinf Fq F) (proChart (Places.Rfin Fq F) F (Places.Rinf Fq F))) :=
    ⟨⟨_, Ideal.IsPrime.comap _ (hK := hQ.1), hne⟩, rfl⟩
  have := hasFiniteQuotients_of_finiteQuot (S := Places.Rinf Fq F)
  exact twist_jt π hQ (p := p) (CP4a.isUnit_cast_Rfin hNd) (CP4a.isUnit_cast_Rinf hNd) hζd
    (fun σ' hσ'' => Kummer.zeta_fixed hζc σ' (by
      have h := Kummer.inertia_le_pi1geo he hq (hP := hQ.1) hσ''
      rwa [hq] at h)) x hx
    (⟨algebraMap Fq[X] F X, isIntegral_algebraMap⟩ : Places.Rfin Fq F)
    (by have h := JacComplete.one_lt_placeVal_inr_x (K := Fq) (F := F) x; exact h)
    _ hpd φ hφQ _ (hφF ζd (by rw [hq]; exact hζc)) hMo χ hχc hχ σ hσ hσ'

section Tau

end Tau

end S3

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Hil =====
section

/-!
# S4-GOS-B, part Hil: Hilbert's formula and `e = |I|` on the charts of a Galois extension

For `IsGaloisGroup G K L` (function fields over `Fq`): the ramification function `iQ`, Hilbert's formula for the
different of `Rinf Fq K → Rinf Fq L`, its vanishing on `Rfin` when the finite inertia groups are trivial,
`deg Diff(L/K) = Σ_{Q | ∞} d_Q deg Q`, and `Σ_{Q | R} |I_Q| deg Q = |G| deg R`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)
open RamanujanPetersson.CupDuality

section Ram

end Ram

section Hil

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]

instance fintype_rinf_places : Fintype (HeightOneSpectrum (Rinf Fq L)) := Fintype.ofFinite _

open Classical in
/-- **Hilbert's formula** at a place over `∞`: `d_Q = Σ_{σ ∈ I_Q, σ ≠ 1} i_Q(σ)`. -/
theorem ordI_differentIdeal_rinf (Q : HeightOneSpectrum (Rinf Fq L)) :
    letI := actRinf Fq K L G
    ordI Q (differentIdeal (Rinf Fq K) (Rinf Fq L)) =
      ∑ σ ∈ (Finset.univ.erase (1 : G)).filter (· ∈ Q.asIdeal.inertia G), iQ L σ Q := by
  letI := actRinf Fq K L G
  haveI := isGaloisGroup_rinf Fq K L G
  letI : Fintype (Q.asIdeal.inertia G) := Fintype.ofFinite _
  rw [ordI_differentIdeal_eq_sum_ramFn (R := Rinf Fq K) (G := G) (L := L) (fun _ _ => rfl) Q]
  have hmap : (Finset.univ.erase (1 : Q.asIdeal.inertia G)).map (Function.Embedding.subtype _) =
      (Finset.univ.erase (1 : G)).filter (· ∈ Q.asIdeal.inertia G) := by
    ext σ
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨fun h => hτ (Subtype.ext h), τ.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨σ, h2⟩, fun h => h1 (congrArg Subtype.val h), rfl⟩
  rw [← hmap, Finset.sum_map]
  rfl

/-- `e_Q = |I_Q|` at a place over `∞`. -/
theorem ramificationIdx'_rinf (Q : HeightOneSpectrum (Rinf Fq L)) :
    letI := actRinf Fq K L G
    (Q.under (Rinf Fq K)).asIdeal.ramificationIdx' Q.asIdeal = Nat.card (Q.asIdeal.inertia G) := by
  letI := actRinf Fq K L G
  haveI := isGaloisGroup_rinf Fq K L G
  exact Swan.ramificationIdx'_under_eq_card (A := Rinf Fq K) G Q

/-- The different of `Rfin Fq K → Rfin Fq L` vanishes where the inertia group is trivial. -/
theorem ordI_differentIdeal_rfin_eq_zero (Q : HeightOneSpectrum (Rfin Fq L))
    (hQ : letI := actRfin Fq K L G; Q.asIdeal.inertia G = ⊥) :
    ordI Q (differentIdeal (Rfin Fq K) (Rfin Fq L)) = 0 := by
  classical
  letI := actRfin Fq K L G
  haveI := isGaloisGroup_rfin Fq K L G
  letI : Fintype (Q.asIdeal.inertia G) := Fintype.ofFinite _
  rw [ordI_differentIdeal_eq_sum_ramFn (R := Rfin Fq K) (G := G) (L := L) (fun _ _ => rfl) Q]
  refine Finset.sum_eq_zero fun σ hσ => absurd ?_ (Finset.ne_of_mem_erase hσ)
  exact Subtype.ext ((Subgroup.eq_bot_iff_forall _).1 hQ σ σ.2)

/-- The fundamental identity at `R | ∞` in inertia form: `Σ_{Q | R} |I_Q| deg Q = |G| deg R`. -/
theorem sum_card_inertia_deg (R : HeightOneSpectrum (Rinf Fq K)) :
    letI := actRinf Fq K L G
    ∑ Q ∈ (finite_under_eq (Rinf Fq K) (B := Rinf Fq L) R).toFinset,
      (Nat.card (Q.asIdeal.inertia G) : ℤ) * (Places.deg Fq Q : ℤ) =
      (Nat.card G : ℤ) * Places.deg Fq R := by
  letI := actRinf Fq K L G
  have := finiteDimensional_ff Fq K L
  have := isSeparable_ff Fq K L
  rw [IsGaloisGroup.card_eq_finrank G K L, ← sum_under_eq_deg Fq (Rinf Fq K) (K := K) (L := L) (B := Rinf Fq L) R]
  exact Finset.sum_congr rfl fun Q _ => by rw [ramificationIdx'_rinf Fq K L G Q]

end Hil

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_PHI =====
section

/-!
# S4-GOS-C, part PHI: the global character `Φ` as a sum over lower ramification groups

For `IsGaloisGroup G K L` and a place `Q | ∞` of `L`: the lower ramification groups `G_{Q,u} ≤ I_Q ≤ G`
(`lowerQ`, from `Swan.inertiaLocData`), their finsets `W_Q(j) = G_{Q,j+1}` (`WQ`), and for `σ ≠ 1`
**`Φ(σ) = Σ_Q Σ_{j < J} [σ ∈ W_Q(j)] deg Q`** (`Phi_eq_sum_WQ`); in characteristic `p` the groups `W_Q(j)`
have order prime to every `l ≠ p` (`not_dvd_card_lowerQ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)

section PhiW

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]

/-- A bound for all `i_Q(σ)`. -/
def Jbd : ℕ := ∑ Q : HeightOneSpectrum (Rinf Fq L), ∑ σ : G, iQ L σ Q

theorem iQ_le_Jbd (σ : G) (Q : HeightOneSpectrum (Rinf Fq L)) : iQ L σ Q ≤ Jbd Fq L G :=
  (Finset.single_le_sum (f := fun σ => iQ L σ Q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)).trans
    (Finset.single_le_sum (f := fun Q => ∑ σ : G, iQ L σ Q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q))

end PhiW

end RamanujanPetersson.GOS

end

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

/-- The Swan conductor of `τ ∘ ι` at a place `Q | ∞`. -/
def swanQ (Q : HeightOneSpectrum (Rinf Fq L)) : ℚ :=
  letI := actRinf Fq K L G
  (locQ Fq K L G Q).ramFn.swan ((τ.comp ι).comp (Q.asIdeal.inertia G).subtype)

end SWB

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_EtPi1Geo_SwB =====
section

/-!
# S4-EtPi1Geo, GOS-C bridge: `swanQ = GalCover.swanInf`

S4-GOS-C states K4 with `swanQ` (S4-Swan's ramification function of the inertia local data on the `Rinf` chart,
base ring `Rinf Fq Fq(X)`), S4-Swan's `swanInf_Lpsi` is about `GalCover.swanInf` (inertia local data on
`infChart`, base ring `O_∞`). Both charts are `integralClosure O_∞ Mf`, the valuations and the chosen uniformizers
agree, and the two inertia groups agree; **`swanQ_eq_swanInf`** is the bridge for `coverOf Rfin Fq(X) Mf hM`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.EtPi1Geo

open Places GalCover GOS

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {Mf : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) Mf]
  [IsGalois (RatFunc Fq) Mf] (hM : Mf ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

/-- **GOS-C bridge**: S4-GOS-C's `swanQ` at a place `Q | ∞` is S4-Swan's `GalCover.swanInf` of the cover
`coverOf Rfin Fq(X) Mf hM` at the same place of `infChart = Rinf`. -/
theorem swanQ_eq_swanInf {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M] {Gf : Type} [Group Gf]
    [Fintype Gf] (ι : (Mf ≃ₐ[RatFunc Fq] Mf) →* Gf) (τ : Representation k Gf M)
    (Q : HeightOneSpectrum (Rinf Fq Mf)) :
    swanQ Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf) ι τ Q =
      (covM Fq hM).swanInf Fq Mf ((τ.comp ι : Representation k (Mf ≃ₐ[RatFunc Fq] Mf) M)) Q := by
  letI := actRinf Fq (RatFunc Fq) Mf (Mf ≃ₐ[RatFunc Fq] Mf)
  exact locData_swan_congr (inertia_rinf_eq Fq hM Q) _ _ rfl rfl (τ.comp ι)

end RamanujanPetersson.EtPi1Geo

end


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

/-- `Σ_{P | ∞} ord_P(1/x) deg P = 1`. -/
theorem degS_rat : degS Fq (divS (Rinf Fq (RatFunc Fq)) (1 / RatFunc.X : RatFunc Fq)) = 1 := by
  have h := degS_inf Fq (RatFunc Fq) (piInfR_ne_zero (Fq := Fq) (F := RatFunc Fq))
  rw [piInfR_rat, Algebra.norm_self, MonoidHom.id_apply, one_div, RatFunc.intDegree_inv, RatFunc.intDegree_X, neg_neg,
    ← one_div] at h
  exact h

theorem ord_deg_le_rat (P : HeightOneSpectrum (Rinf Fq (RatFunc Fq))) :
    Places.ord P (1 / RatFunc.X : RatFunc Fq) * (Places.deg Fq P : ℤ) ≤ 1 := by
  have h := degS_rat Fq
  rw [degS, Finsupp.sum] at h
  rw [← h]
  exact Finset.single_le_sum
    (f := fun Q => (divS (Rinf Fq (RatFunc Fq)) (1 / RatFunc.X : RatFunc Fq)) Q * (Places.deg Fq Q : ℤ))
    (fun Q _ => term_nonneg_rat Fq Q) (mem_support_invX Fq P)

/-- Every place of `𝔽_q(x)` over `∞` has `ord(1/x) = 1` and degree one. -/
theorem ord_deg_rat (P : HeightOneSpectrum (Rinf Fq (RatFunc Fq))) :
    Places.ord P (1 / RatFunc.X : RatFunc Fq) = 1 ∧ Places.deg Fq P = 1 := by
  have h1 := ord_deg_le_rat Fq P
  have h2 := one_le_ord_invX Fq P
  have h3 : (1 : ℤ) ≤ Places.deg Fq P := by exact_mod_cast Places.deg_pos Fq P
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ Places.ord P (1 / RatFunc.X : RatFunc Fq) by omega)
  have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ Places.deg Fq P by omega)
  constructor
  · linarith
  · have : (Places.deg Fq P : ℤ) ≤ 1 := by linarith
    omega

/-- There is exactly one place of `𝔽_q(x)` over `∞`. -/
theorem infPlace_eq_rat (P P' : HeightOneSpectrum (Rinf Fq (RatFunc Fq))) : P = P' := by
  classical
  by_contra hne
  have h := degS_rat Fq
  rw [degS, Finsupp.sum] at h
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun Q => (divS (Rinf Fq (RatFunc Fq)) (1 / RatFunc.X : RatFunc Fq)) Q * (Places.deg Fq Q : ℤ))
    (s := {P, P'}) (t := (divS (Rinf Fq (RatFunc Fq)) (1 / RatFunc.X : RatFunc Fq)).support)
    (fun Q _ => mem_support_invX Fq Q) (fun Q _ _ => term_nonneg_rat Fq Q)
  rw [Finset.sum_pair hne, h] at hle
  simp only [divS_apply] at hle
  rw [(ord_deg_rat Fq P).1, (ord_deg_rat Fq P).2, (ord_deg_rat Fq P').1, (ord_deg_rat Fq P').2] at hle
  norm_num at hle

end RAT

end

end RamanujanPetersson.GOS


end

-- ===== S4.Def_RP_EtOrth_CntA =====
section

/-!
# S4-EtOrth, part 21 (COUNT, freeness): the AS character on a `Λ`-module

For the Artin-Schreier cover of `f` with `π₁^geo ↠ Gal(M_f/K)` and `ψ : 𝔽_q → Λ` with `ψ a - 1` a unit:
**`asRepW`** (`g ↦ ψ(val g)` acting by scalars on a `Λ`-module `W`), **`subsingleton_h2c_asRepW`** (`H²_c = 0`),
**`cx1_surjective_asRepW`** (the cone differential is onto: `H2K ≅ H²_c = 0` by `h2Equiv_lisse`) and
**`card_h1c_asRepW_l`** (`|H¹_c| = |W|^(N-1)` for `W` killed by `l`, from `finrank_h1c_as`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial IsDedekindDomain Representation

noncomputable section

namespace RamanujanPetersson.EtOrth

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a PerfectCx

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- **`H²_c = 0`** for the scalar AS character when some `ψ a - 1` is a unit. -/
theorem subsingleton_h2c_asRepW {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N)
    (hgeo : (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq f) = ⊤)
    {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1))
    (W : Type) [AddCommGroup W] [Module Λ W] :
    Subsingleton (H2c ((asRepW Fq f h ψ W).comp (asPi Fq f))
      (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))) := by
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨σ, hσ⟩ : ∃ σ : asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f, h.val σ = a :=
    (h.val_bijective (Classical.choice (nonempty_infPlace Fq (asMf Fq f)))).2 a
  have hσ' : σ ∈ (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).map (asPi Fq f) :=
    hgeo ▸ Subgroup.mem_top σ
  obtain ⟨γ, hγ, hγσ⟩ := Subgroup.mem_map.1 hσ'
  have hv : h.val (asPi Fq f γ) = a := (congrArg h.val hγσ).trans hσ
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective _ x
  refine (Coinvariants.mk_eq_zero _).2 (Coinvariants.mem_ker_of_eq ⟨γ, hγ⟩ (b • w) w ?_)
  show ψ (h.val (asPi Fq f γ)) • (b • w) - b • w = w
  have e : ψ a • (b • w) - b • w = ((ψ a - 1) * b) • w := by
    rw [sub_mul, one_mul, sub_smul, mul_smul]
  rw [hv, e, hb, one_smul]

end AS

end RamanujanPetersson.EtOrth

end

end


