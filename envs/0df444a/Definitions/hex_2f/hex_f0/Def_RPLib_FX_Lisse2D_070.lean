-- Prove2me | Definitions.hex_2f.hex_f0.Def_RPLib_FX_Lisse2D_070
-- name    : RPLib_FX_Lisse2D_070
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:32:51.121722+00:00
-- url     : https://prove2.me/theorems/2ff0f34e-e76f-5262-a25f-958b7070a007
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 070
-- statement:
--   File 070 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
--   * `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
--   * `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
--   * `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
--   * `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_58.hex_c2.Def_RPLib_FX_Lisse2D_066

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 070

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S4.Def_RP_PicDescent_D4b`: S4-PicDescent, part D4b: contraction of places for a constant field extension
* `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
* `S4.Def_RP_JacSymB_Glue`: S4-JacSymB, file G1: gluing the charts `Sym^g B_A` to `Sym^g X` (L12)
* `S4.Def_RP_JacSymB_ExistAlg`: S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)
* `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_GOS_B_Cov`: S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)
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

/-! ### Norm bridge -/

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- The places of `F` (relative to the chosen separating element `x`): the finite places
(`HeightOneSpectrum` of `Rfin`) and the places over `x = ∞` (`HeightOneSpectrum` of `Rinf`). -/
abbrev Place : Type _ := HeightOneSpectrum (Rfin Fq F) ⊕ HeightOneSpectrum (Rinf Fq F)

/-- Divisors: finitely supported `ℤ`-valued functions on places. -/
abbrev Divisor : Type _ := Place Fq F →₀ ℤ

variable {Fq F}

/-- The degree of a place over `Fq` (the `Fq`-dimension of its residue field). -/
def Place.deg : Place Fq F → ℕ :=
  Sum.elim (_root_.RamanujanPetersson.Places.deg Fq) (_root_.RamanujanPetersson.Places.deg Fq)

/-- The order of `f` at a place. -/
def Place.ord : Place Fq F → F → ℤ :=
  Sum.elim (fun P f => _root_.RamanujanPetersson.Places.ord P f)
    (fun P f => _root_.RamanujanPetersson.Places.ord P f)

@[simp] theorem Place.deg_inl (P : HeightOneSpectrum (Rfin Fq F)) :
    Place.deg (Sum.inl P : Place Fq F) = _root_.RamanujanPetersson.Places.deg Fq P := rfl
@[simp] theorem Place.deg_inr (P : HeightOneSpectrum (Rinf Fq F)) :
    Place.deg (Sum.inr P : Place Fq F) = _root_.RamanujanPetersson.Places.deg Fq P := rfl
@[simp] theorem Place.ord_inl (P : HeightOneSpectrum (Rfin Fq F)) (f : F) :
    Place.ord (Sum.inl P : Place Fq F) f = _root_.RamanujanPetersson.Places.ord P f := rfl
@[simp] theorem Place.ord_inr (P : HeightOneSpectrum (Rinf Fq F)) (f : F) :
    Place.ord (Sum.inr P : Place Fq F) f = _root_.RamanujanPetersson.Places.ord P f := rfl

theorem Place.deg_pos (P : Place Fq F) : 0 < P.deg := by
  rcases P with P | P
  exacts [_root_.RamanujanPetersson.Places.deg_pos Fq P, _root_.RamanujanPetersson.Places.deg_pos Fq P]

theorem Place.ord_mul (P : Place Fq F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord (f * g) = P.ord f + P.ord g := by
  rcases P with P | P
  exacts [_root_.RamanujanPetersson.Places.ord_mul P hf hg, _root_.RamanujanPetersson.Places.ord_mul P hf hg]

theorem Place.ord_div (P : Place Fq F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord (f / g) = P.ord f - P.ord g := by
  rcases P with P | P
  exacts [_root_.RamanujanPetersson.Places.ord_div P hf hg, _root_.RamanujanPetersson.Places.ord_div P hf hg]

/-- The degree of a divisor. -/
def Divisor.deg (D : Divisor Fq F) : ℤ := D.sum fun P n => n * (P.deg : ℤ)

theorem Divisor.deg_add (D E : Divisor Fq F) : Divisor.deg (D + E) = D.deg + E.deg := by
  unfold Divisor.deg
  rw [Finsupp.sum_add_index'] <;> intros <;> ring

theorem Divisor.deg_neg (D : Divisor Fq F) : Divisor.deg (-D) = -D.deg := by
  unfold Divisor.deg
  rw [Finsupp.sum_neg_index (fun _ => by ring), Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Divisor.deg_sub (D E : Divisor Fq F) : Divisor.deg (D - E) = D.deg - E.deg := by
  rw [sub_eq_add_neg, Divisor.deg_add, Divisor.deg_neg, sub_eq_add_neg]

theorem Divisor.deg_single (P : Place Fq F) (n : ℤ) : Divisor.deg (Finsupp.single P n : Divisor Fq F) = n * P.deg := by
  unfold Divisor.deg
  rw [Finsupp.sum_single_index (by ring)]

theorem Divisor.deg_sumElim (D : HeightOneSpectrum (Rfin Fq F) →₀ ℤ)
    (E : HeightOneSpectrum (Rinf Fq F) →₀ ℤ) :
    Divisor.deg (D.sumElim E : Divisor Fq F) = degS Fq D + degS Fq E := by
  unfold Divisor.deg
  rw [Finsupp.sum_sumElim]
  rfl

/-- The principal divisor of `f` (the zero divisor for `f = 0`). -/
def div (f : F) : Divisor Fq F := (divS (Rfin Fq F) f).sumElim (divS (Rinf Fq F) f)

@[simp] theorem div_apply (f : F) (P : Place Fq F) : div f P = P.ord f := by
  rcases P with P | P <;> rfl

theorem div_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : (div (f * g) : Divisor Fq F) = div f + div g := by
  ext P
  simp only [div_apply, Finsupp.coe_add, Pi.add_apply, P.ord_mul hf hg]

theorem div_div {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : (div (f / g) : Divisor Fq F) = div f - div g := by
  ext P
  simp only [div_apply, Finsupp.coe_sub, Pi.sub_apply, P.ord_div hf hg]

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

theorem towerInf : letI := algInf h; IsScalarTower (Rinf Fq F) (Rinf L F') F' := by
  letI := algInf h
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  rw [IsScalarTower.algebraMap_apply (Rinf Fq F) F F' a]
  exact (algebraMap_toA' h.linearIndependent h.span (injInf Fq F) (injInf L F') h.inf a).symm

end ConstPlaces

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_PicDescent_E1 =====
section

/-!
# S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools

* `hos_ext_ord`, `place_ext_ord`: a place is determined by its order function (and its side);
* `ringHom_ext_of_constExt`: a ring map out of `F' = L ⊗ F` is determined on `F` and on `L`;
* for `n ∣ N` (instance `Fact (n ∣ N)`): `Lc_le`, `Fc_le`, the inclusion algebras `L_n → L_N`, `F_n → F_N`,
  `L_n → F_N` with their towers, `pbLL : PowerBasis L_n L_N`, and
  **`isConstExt_pair hk : RR.IsConstExt L_n F_n L_N F_N (pbLL ..).basis`** (`F_N / F_n` is again a constant
  field extension, so all of parts C and D apply to it);
* Frobenius bookkeeping: `frobL_LL_apply` (`x ↦ x ^ (q ^ n)`), `frobL_pow_apply`, `frobL_algebraMap_LL`.
-/

set_option autoImplicit false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section ExtTools

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- A place is determined by its side and its order function. -/
theorem place_ext_ord {P1 P2 : Place Fq F} (hs : P1.isLeft = P2.isLeft)
    (h : ∀ f : F, P1.ord f = P2.ord f) : P1 = P2 := by
  rcases P1 with P1 | P1 <;> rcases P2 with P2 | P2
  · exact congrArg Sum.inl (hos_ext_ord (K := F) h)
  · simp at hs
  · simp at hs
  · exact congrArg Sum.inr (hos_ext_ord (K := F) h)

end ExtTools

section Pair

end Pair

section PairFF

end PairFF

end RamanujanPetersson.PicDescent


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

theorem isLocalization_chartMap [DecidableEq k] (hx : Transcendental k x) {A A' : Finset k} (h : A ⊆ A') {c0 : k}
    (hc0 : c0 ∈ A) :
    letI := (chartMap x g h).toRingHom.toAlgebra
    IsLocalization.Away (normS k (g := g) (⟨wt x c0 (A' \ A), wt_mem_chartRing hx hc0 _⟩ : chartRing x A))
      (SymRing k (chartRing x A') g) :=
  isLocalization_symMap _ (Subalgebra.inclusion_injective _) _ (isUnit_inclusion_wt hx h hc0) fun b' => by
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_chartRing hx hc0 b'.2
    exact ⟨n, ⟨_, hn⟩, Subtype.ext (by simp)⟩

theorem mem_basicOpen_of_comap [DecidableEq k] (hx : Transcendental k x) {A A' : Finset k} (h : A ⊆ A') {c0 : k}
    (hc0 : c0 ∈ A) (p : PrimeSpectrum (SymRing k (chartRing x A') g)) :
    normS k (g := g) (⟨wt x c0 (A' \ A), wt_mem_chartRing hx hc0 _⟩ : chartRing x A) ∉
      (PrimeSpectrum.comap (chartMap x g h).toRingHom p).asIdeal := by
  letI := (chartMap x g h).toRingHom.toAlgebra
  haveI := isLocalization_chartMap (g := g) hx h hc0
  rw [← PrimeSpectrum.mem_basicOpen, ← SetLike.mem_coe,
    ← PrimeSpectrum.localization_away_comap_range (SymRing k (chartRing x A') g)]
  exact ⟨p, rfl⟩

end GlueAlg

section GlueScheme

universe u

end GlueScheme

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacSymB_ExistAlg =====
section

/-!
# S4-JacSymB, file H2c: ring-level valuative existence for `Sym^g X` (L12)

Given a ring map `φ : Sym^g B_{c} → K` (`K = Frac O`, `O` a valuation ring) compatible with `μ : k → O`, there is
`d = c + t` such that `φ` extends to `φ' : Sym^g B_{c,d} → K` and `φ' ∘ (Sym^g B_{d} → Sym^g B_{c,d})` lands in `O`.
Proof: `t` from `exists_taylor_integral` applied to `P = φ(E(u_c))`; the Taylor identity `N(1 - t u_c) E(u_d) =
E(u_c)(X + t)` puts the coefficients of `E(u_d)` into `O`; `Sym^g B_d` is integral over them (`exists_monic_genE`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacSym

section ExistAlg

open Polynomial

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] {x : F} {g : ℕ}

variable [DecidableEq k]

/-- Ring-level valuative existence: `φ : Sym^g B_{c} → K` extends over `B_{c,d}` with `Sym^g B_{d}` landing in `O`. -/
theorem exists_valuative_lift [Infinite k] (hx : Transcendental k x) (c : k) {O K : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] (μ : k →+* O)
    (φ : SymRing k (chartRing x {c}) g →+* K) (hμ : ∀ a, algebraMap O K (μ a) = φ (algebraMap k _ a)) :
    ∃ (d : k) (φ' : SymRing k (chartRing x {c, d}) g →+* K) (φ'' : SymRing k (chartRing x {d}) g →+* O),
      φ'.comp (chartMap x g (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c {d}))).toRingHom = φ ∧
      (algebraMap O K).comp φ'' = φ'.comp (chartMap x g (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))).toRingHom ∧
      φ''.comp (algebraMap k _) = μ := by
  set w := ucB x (Finset.mem_singleton_self c) with hw
  set P : K[X] := (genPoly (k := k) (g := g) w).map φ with hP
  have hP0 : P.eval 0 = 1 := by rw [hP, eval_zero_map, genPoly_eval_zero, map_one]
  have hPne : P ≠ 0 := fun h => by
    rw [h, eval_zero] at hP0
    exact zero_ne_one hP0
  obtain ⟨t, hev, hcoef⟩ := exists_taylor_integral μ P hPne
  simp only [hμ] at hev hcoef
  choose o ho using hcoef
  have h1 : ({c} : Finset k) ⊆ {c, c + t} := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c _)
  have h2 : ({c + t} : Finset k) ⊆ {c, c + t} :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let _ := (chartMap x g h1).toRingHom.toAlgebra
  have := isLocalization_chartMap (g := g) hx h1 (Finset.mem_singleton_self c)
  set Nw := normS k (g := g)
    (⟨wt x c ({c, c + t} \ {c}), wt_mem_chartRing hx (Finset.mem_singleton_self c) _⟩ : chartRing x {c}) with hNdef
  have hNw : Nw = normS k (1 - algebraMap k (chartRing x {c}) t * w) := by
    rw [hNdef]
    congr 1
    exact Subtype.ext ((wt_pair_eq hx c t).trans rfl)
  have hφN : φ Nw = P.eval (φ (algebraMap k _ t)) := by
    rw [hNw, ← genPoly_eval, hP, eval_map, eval₂_hom]
  have hunit : IsUnit (φ Nw) := by
    rw [hφN]
    exact hev.isUnit
  let φ' : SymRing k (chartRing x {c, c + t}) g →+* K := IsLocalization.Away.lift Nw hunit
  have hφ'c : φ'.comp (chartMap x g h1).toRingHom = φ := IsLocalization.Away.lift_comp Nw hunit
  -- the Taylor identity on `B_{c,d}`
  set a := ucB x (h1 (Finset.mem_singleton_self c)) with ha
  set wd := ucB x (Finset.mem_singleton_self (c + t)) with hwd
  set b := ucB x (h2 (Finset.mem_singleton_self (c + t))) with hb
  have hab : (1 - algebraMap k (chartRing x {c, c + t}) t * a) * b = a := by
    apply Subtype.ext
    change (1 - algebraMap k F t * uc x c) * uc x (c + t) = uc x c
    have hc0 := sub_ne_zero_of_tr hx c
    have hd0 := sub_ne_zero_of_tr hx (c + t)
    rw [map_add] at hd0
    simp only [uc, map_add]
    field_simp
    ring
  have hT := congrArg (Polynomial.map φ') (genPoly_taylor (k := k) (g := g) a b t hab)
  have hNa : φ' (normS k (g := g) (1 - algebraMap k (chartRing x {c, c + t}) t * a)) = φ Nw := by
    have e : normS k (g := g) (1 - algebraMap k (chartRing x {c, c + t}) t * a) = chartMap x g h1 Nw := by
      rw [hNw, chartMap, symMap_normS]
      congr 1
    rw [e]
    exact DFunLike.congr_fun hφ'c Nw
  have hPa : (genPoly (k := k) (g := g) a).map φ' = P := by
    have e : genPoly (k := k) (g := g) a = (genPoly w).map (chartMap x g h1).toRingHom :=
      (symMap_genPoly (Subalgebra.inclusion (chartRing_mono x h1)) w).symm
    rw [e, Polynomial.map_map, hφ'c]
  have hlam : φ' (algebraMap k (SymRing k (chartRing x {c, c + t}) g) t) = φ (algebraMap k _ t) := by
    rw [← AlgHom.commutes (chartMap x g h1) t]
    exact DFunLike.congr_fun hφ'c _
  rw [Polynomial.map_mul, map_C, map_taylor, hNa, hPa, hlam, hφN] at hT
  have eb : genPoly (k := k) (g := g) b = (genPoly wd).map (chartMap x g h2).toRingHom :=
    (symMap_genPoly (Subalgebra.inclusion (chartRing_mono x h2)) wd).symm
  have hQ : ∀ j, algebraMap O K (o j) = φ' (chartMap x g h2 ((genPoly (k := k) (g := g) wd).coeff j)) := by
    intro j
    have e1 := congrArg (fun p => p.coeff j) hT
    simp only [coeff_C_mul] at e1
    rw [← ho j] at e1
    have e2 := mul_left_cancel₀ hev (e1.trans (mul_comm _ _))
    rw [← e2, coeff_map, eb, coeff_map]
    rfl
  have hΦk : ∀ a, algebraMap O K (μ a) = (φ'.comp (chartMap x g h2).toRingHom) (algebraMap k _ a) := by
    intro a
    rw [hμ]
    change _ = φ' (chartMap x g h2 (algebraMap k _ a))
    rw [AlgHom.commutes, ← AlgHom.commutes (chartMap x g h1) a]
    exact (DFunLike.congr_fun hφ'c _).symm
  have hs : ∀ s : SymRing k (chartRing x {c + t}) g, ∃ p : (MvPolynomial ℕ k)[X], p.Monic ∧
      p.eval₂ (MvPolynomial.aeval fun j => (genPoly (k := k) (g := g) wd).coeff j).toRingHom s = 0 := by
    intro s
    obtain ⟨p, hpm, hp⟩ := exists_monic_genE (k := k) (g := g) wd (hint_chartRing_single (x := x) (c + t)) s.1
    refine ⟨p, hpm, Subtype.val_injective ?_⟩
    have e : (SymRing k (chartRing x {c + t}) g).val.toRingHom.comp
        (MvPolynomial.aeval (R := k) fun j => (genPoly (k := k) (g := g) wd).coeff j).toRingHom =
        (MvPolynomial.aeval (R := k) fun j => (genE (k := k) (g := g) wd).coeff j).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        exact coeff_genPoly wd j
    change (SymRing k (chartRing x {c + t}) g).val.toRingHom (p.eval₂ _ s) =
      (SymRing k (chartRing x {c + t}) g).val.toRingHom 0
    rw [Polynomial.hom_eval₂, e, map_zero]
    exact hp
  have hrange : (φ'.comp (chartMap x g h2).toRingHom).range ≤ (algebraMap O K).range := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨y, hy⟩ := mem_range_of_monic μ _ hΦk _ o hQ s (hs s)
    exact ⟨y, hy⟩
  let e : O ≃+* (algebraMap O K).range :=
    (AlgEquiv.ofInjective (Algebra.ofId O K) (IsFractionRing.injective _ _)).toRingEquiv
  let φ'' := e.symm.toRingHom.comp ((Subring.inclusion hrange).comp (RingHom.rangeRestrict _))
  have hφ'' : (algebraMap O K).comp φ'' = φ'.comp (chartMap x g h2).toRingHom := by
    ext s
    exact congr_arg Subtype.val (e.apply_symm_apply _)
  refine ⟨c + t, φ', φ'', hφ'c, hφ'', ?_⟩
  ext a
  apply IsFractionRing.injective O K
  rw [hΦk a]
  exact DFunLike.congr_fun hφ'' (algebraMap k _ a)

end ExistAlg

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacFrob_BrC =====
section

/-!
# S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`

* generic (a constant field extension `h`): `isIntegral_algFin/Inf h` (the ring pairs are integral),
  `coe_algFin/Inf h` (the pair maps are the field inclusion);
* `coe_incF`; `finR_pair`, `infR_pair` (`finR m ∘ (pair map) = finR i` for `lev i ∣ lev m`);
* **`isIntegral_finR j`, `isIntegral_infR j`**: `Rfin(F-bar)` (`Rinf(F-bar)`) is integral over the level ring;
* generic `asIdeal_contFin/Inf h` (the level contraction is `comap` of the pair map);
* `contFinB j`, `contInfB j` (`w ↦ w ∩ Rfin_j` via `HeightOneSpectrum.under`), `asIdeal_contFinB/InfB` (`= comap (finR j)`),
  `mem_contFinB`, `mem_contInfB`; `contB_inl/inr`, `contractNN_inl/inr`;
* **`contB j : Place (F-bar) → Place (F_{lev j})`**; `isLeft_contB`; **`contractNN_contB`** (compatible with the
  contractions between levels); **`exists_contB_eq`** (lying over); **`finite_contB`** (finite fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section PairInt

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

theorem coe_algInf (a : Rinf Fq F) :
    letI := algInf h
    ((algebraMap (Rinf Fq F) (Rinf L F') a : Rinf L F') : F') = algebraMap F F' (a : F) := by
  letI := algInf h; haveI := towerInf h
  exact (IsScalarTower.algebraMap_apply (Rinf Fq F) (Rinf L F') F' a).symm.trans
    (IsScalarTower.algebraMap_apply (Rinf Fq F) F F' a)

end PairInt

section Cont

end Cont

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrD =====
section

/-!
# S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count

* generic: `deg_eq_one_of_const` (a place all of whose residues are constants has degree `1`),
  `exists_const_of_isAlgClosed` (over an algebraically closed field every residue is a constant);
* generic (constant field extensions): `exists_sum_fin/inf` (`A' = Σ L · A`), `const_of_base_fin/inf`;
* `degOne`: every place of `F-bar` contracts to a degree-1 place at all large levels;
* `sepB`, `contB_ne_mono`: places of `F-bar` are separated by their contractions;
* `uniqB`, `fibreB`, `exists_fibreB_singleton`: over a degree-1 level place there is exactly one place of `F-bar`;
* **`card_fibreB`**: `#{P | contB j P = Q} = deg Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section GenDeg

end GenDeg

section Gen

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

/-- `Rinf L F' = Σ_j L c_j · Rinf Fq F`. -/
theorem exists_sum_inf (y : Rinf L F') :
    letI := algInf h
    ∃ a : ι → Rinf Fq F, y = ∑ j, algebraMap L (Rinf L F') (c j) * algebraMap (Rinf Fq F) (Rinf L F') (a j) := by
  letI := algInf h
  have hy : (y : F') ∈ Submodule.span F (Set.range fun j => algebraMap L F' (c j)) := h.span Submodule.mem_top
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hy
  have hmem : ∀ j, f j ∈ (algebraMap (Rinf Fq F) F).range := (h.inf f).1 (hf ▸ ⟨y, rfl⟩)
  choose a ha using hmem
  refine ⟨a, Subtype.ext ?_⟩
  rw [← hf, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MulMemClass.coe_mul, coe_algInf h (a j), Algebra.smul_def, ← ha j, mul_comm]
  try rfl

/-- If the base ring has constant residues mod `I`, so has `Rinf L F'`. -/
theorem const_of_base_inf (I : Ideal (Rinf L F')) :
    letI := algInf h
    (∀ a : Rinf Fq F, ∃ l : L, algebraMap (Rinf Fq F) (Rinf L F') a - algebraMap L (Rinf L F') l ∈ I) →
      ∀ y : Rinf L F', ∃ l : L, y - algebraMap L (Rinf L F') l ∈ I := by
  letI := algInf h
  intro hb y
  obtain ⟨a, hy⟩ := exists_sum_inf h y
  choose l hl using fun j => hb (a j)
  refine ⟨∑ j, c j * l j, ?_⟩
  rw [hy, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [map_mul, ← mul_sub]
  exact I.mul_mem_left _ (hl j)

end Gen

section DegOne

end DegOne

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_GOS_B_Cov =====
section

/-!
# S4-GOS-B, part Cov: the concrete cover `M ⊆ K_U` over `K = 𝔽_q(X)` (O4u, O8b)

`M` finite Galois over `K = RatFunc 𝔽_q`, `G = Gal(M/K)`:
* `rfinEquiv`: `R_fin(M) ≃ O_M` (the integral closure of `R_fin(K)` in `M` used by S4-Lefschetz), `G`-equivariant
  (`rfinEquiv_smul`);
* `hun_rfin`: every prime of `R_fin(M)` has trivial inertia if `M` is unramified over `R_fin(K)`;
  **`hfin_of_unram`** (O4u): the `hfin` hypothesis of `chiPC_eq_Phi_of`;
* `iotaG`: `Gal(M/K) →* Gf` with `iotaG (resPt σ) = π σ` (O8b), injective; surjective if `π` is.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places GalCover CurveCoh Lefschetz

section Cov

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (M : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))) [FiniteDimensional (RatFunc Fq) M]
  [IsGalois (RatFunc Fq) M]

/-- `R_fin(M)` is the integral closure of `R_fin(K)` in `M`. -/
def rfinEquiv : Rfin Fq M ≃ₐ[Rfin Fq (RatFunc Fq)] integralClosure (Rfin Fq (RatFunc Fq)) M :=
  IsIntegralClosure.equiv (Rfin Fq (RatFunc Fq)) (Rfin Fq M) M (integralClosure (Rfin Fq (RatFunc Fq)) M)

theorem rfinEquiv_val (x : Rfin Fq M) :
    ((rfinEquiv Fq M x : integralClosure (Rfin Fq (RatFunc Fq)) M) : M) = (x : M) :=
  IsIntegralClosure.algebraMap_equiv (Rfin Fq (RatFunc Fq)) (Rfin Fq M) M
    (integralClosure (Rfin Fq (RatFunc Fq)) M) x

end Cov

end

end RamanujanPetersson.GOS


end


