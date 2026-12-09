-- Prove2me | Definitions.hex_56.hex_73.Def_RPLib_FX_Lisse2D_024
-- name    : RPLib_FX_Lisse2D_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:00:58.717038+00:00
-- url     : https://prove2.me/theorems/5673f8e6-2d5d-537c-b041-7164144a32a9
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 024
-- statement:
--   File 024 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
--   * `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
--   * `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
--   * `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
--   * `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
--   * `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
--   * `S4.Def_RP_CP4a_HypC`: S4-CP4a, part g3: the place at infinity of `y² = x⁵ + 1`
--   * `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
--   * `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
--   * `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
--   * `S4.Def_RP_JacFrob_BrO`: S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_CoreB_Triv`: Core B, O2: the genus 0 case
--   * `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
--   * `S4.Def_RP_GOS_B_Cot`: S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)
--   * `S4.Def_RP_GOS_B_Deg`: S4-GOS-B, part Deg: the fundamental identity in degree form
--   * `S4.Def_RP_GOS_B_PlKc`: S4-GOS-B, part PlKc: a function field over `𝔽_q` and over its full constant field `k_E` (O6d glue)
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_17.Def_RPLib_FX_Lisse2D_021
import Definitions.hex_ff.hex_a3.Def_RPLib_FX_Lisse2D_022

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 024

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_A`: 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs
* `S3.RR_A`: Riemann-Roch, part A: the abstract repartition (adele) calculus
* `S3.RR_B`: Riemann-Roch, part B: the index formula, Weil differentials and the Riemann-Roch theorem
* `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.SB_Transport`: Transport of places along automorphisms of a function field (obligation O1)
* `S4.Def_RP_PicDescent_E1`: S4-PicDescent, part E1: the pair `(L_n, F_n) ⊂ (L_N, F_N)` for `n ∣ N`, and extensionality tools
* `S4.Def_RP_CP4a_Lift`: S4-CP4a, part f4: inertia lifting (`BdryLift`) holds
* `S4.Def_RP_CP4a_HypC`: S4-CP4a, part g3: the place at infinity of `y² = x⁵ + 1`
* `S4.Def_RP_JacRRFam_A`: Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)
* `S4.Def_RP_JacRRFam_C`: Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains
* `S4.Def_RP_JacSymA_A`: S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacFrob_SigPl`: S4-JacFrob, part SigPl: `σ_*` on places, divisors and `Pic` of `F-bar / k-bar`
* `S4.Def_RP_JacFrob_BrO`: S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_CoreB_Triv`: Core B, O2: the genus 0 case
* `S4.Def_RP_Cone_ResBdry`: S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level
* `S4.Def_RP_GOS_B_Cot`: S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)
* `S4.Def_RP_GOS_B_Deg`: S4-GOS-B, part Deg: the fundamental identity in degree form
* `S4.Def_RP_GOS_B_PlKc`: S4-GOS-B, part PlKc: a function field over `𝔽_q` and over its full constant field `k_E` (O6d glue)
-/

set_option autoImplicit false

-- ===== S3.Places_A =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 1. Cardinality of quotients of Dedekind domains and of free modules over PIDs -/

section CardQuot

end CardQuot

section NormCard

end NormCard

section PolyCard

end PolyCard

/-! ## 2. The valuation ring at infinity of `Fq(x)` -/

section Oinf

variable (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]

@[simp] theorem coe_algebraMap_Oinf (c : Fq) :
    ((algebraMap Fq (Oinf Fq) c : Oinf Fq) : RatFunc Fq) = algebraMap Fq (RatFunc Fq) c := rfl

instance : IsScalarTower Fq (Oinf Fq) (RatFunc Fq) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem X_ne_zero' : (RatFunc.X : RatFunc Fq) ≠ 0 := RatFunc.X_ne_zero

instance : Infinite (Oinf Fq) := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  exact IsDiscreteValuationRing.not_isField (Oinf Fq) (Finite.isField_of_domain (Oinf Fq))

end Oinf

/-! ## 3. Places of a Dedekind domain with finite residue rings: degree, order, divisors -/

section Generic

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra Fq S]

/-- Every nonzero principal ideal has finite index. -/
class FiniteQuot : Prop where
  finite : ∀ a : S, a ≠ 0 → Finite (S ⧸ Ideal.span {a})

variable {S}

/-- The degree of a place: the `Fq`-dimension of its residue field. -/
def deg (P : HeightOneSpectrum S) : ℕ := Module.finrank Fq (S ⧸ P.asIdeal)

variable [FiniteQuot S]

instance finite_residue (P : HeightOneSpectrum S) : Finite (S ⧸ P.asIdeal) := by
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  have := FiniteQuot.finite (S := S) a ha0
  exact Finite.of_surjective _
    (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).mpr haP))

instance moduleFinite_residue (P : HeightOneSpectrum S) : Module.Finite Fq (S ⧸ P.asIdeal) :=
  Module.Finite.of_finite

theorem card_residue_eq (P : HeightOneSpectrum S) :
    Nat.card (S ⧸ P.asIdeal) = Fintype.card Fq ^ deg Fq P := by
  rw [Module.natCard_eq_pow_finrank (K := Fq), Nat.card_eq_fintype_card (α := Fq)]; rfl

theorem deg_pos (P : HeightOneSpectrum S) : 0 < deg Fq P := by
  have : Nontrivial (S ⧸ P.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr P.isPrime.ne_top
  exact Module.finrank_pos

variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

/-- The order of `f` at `P` (`0` for `f = 0`). -/
def ord (P : HeightOneSpectrum S) (f : K) : ℤ := -WithZero.log (P.valuation K f)

/-- The multiplicity of `P` in the ideal `(a)`. -/
def cnt (P : HeightOneSpectrum S) (a : S) : ℕ :=
  (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {a})).factors

theorem ord_algebraMap (P : HeightOneSpectrum S) {a : S} (ha : a ≠ 0) :
    ord P (algebraMap S K a) = cnt P a := by
  rw [ord, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_def, if_neg ha,
    WithZero.log_exp, neg_neg, cnt]

theorem ord_mul (P : HeightOneSpectrum S) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord P (f * g) = ord P f + ord P g := by
  rw [ord, ord, ord, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hf)
    ((Valuation.ne_zero_iff _).mpr hg)]; ring

theorem ord_div (P : HeightOneSpectrum S) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord P (f / g) = ord P f - ord P g := by
  rw [ord, ord, ord, map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).mpr hf)
    ((Valuation.ne_zero_iff _).mpr hg)]; ring

theorem finite_cnt {a : S} (ha : a ≠ 0) : {P : HeightOneSpectrum S | cnt P a ≠ 0}.Finite := by
  have h := Filter.eventually_cofinite.mp (Associates.finite_factors (I := Ideal.span {a})
    (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]))
  refine h.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, cnt] at hP ⊢
  exact_mod_cast hP

/-- Degree of a divisor supported on the places of `S`. -/
def degS (D : HeightOneSpectrum S →₀ ℤ) : ℤ := D.sum fun P n => n * (deg Fq P : ℤ)

theorem degS_sub (D E : HeightOneSpectrum S →₀ ℤ) : degS Fq (D - E) = degS Fq D - degS Fq E := by
  unfold degS
  rw [Finsupp.sum_sub_index]
  intro P a b; ring

end Generic

end RamanujanPetersson.Places

end

end

-- ===== S3.RR_A =====
section

/-!
# Riemann-Roch, part A: the abstract repartition (adele) calculus

Weil's proof of Riemann-Roch (Stichtenoth, *Algebraic Function Fields and Codes*, ch. 1) with
repartitions whose entries lie in `F` itself (no completions).  Everything here is ABSTRACT:
a field `F` over a finite field `Fq` with a family `v : ι → Valuation F ℤᵐ⁰` of valuations
(the places) and degrees `deg : ι → ℕ`.  The axioms used are collected in `Data.Axioms`;
part C discharges them for function fields (`RamanujanPetersson.Places`).

All index bookkeeping is done with `AddSubgroup.relIndex` (unconditionally multiplicative,
`0` encodes an infinite index) and converted to `Module.finrank` only for `L(D)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

/-! ### Group-theoretic index lemmas -/

section Index

end Index

/-! ### Exponential helpers -/

/-! ### Abstract data -/

namespace Data

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! #### Divisors -/

/-! #### Balls, adeles and Riemann-Roch spaces -/

theorem mem_adeles {α : ι → F} : α ∈ d.adeles ↔ {i | 1 < d.v i (α i)}.Finite := Iff.rfl

theorem const_injective [Nonempty ι] : Function.Injective d.const := fun f g h => by
  have := congr_fun h (Classical.arbitrary ι)
  simpa using this

theorem Fs_le_adeles : d.Fs ≤ d.adeles := by
  rintro _ ⟨f, rfl⟩
  by_cases hf : f = 0
  · subst hf; simp
  · refine (d.finite_ne_one f hf).subset fun i hi => ?_
    exact ne_of_gt hi

/-- The Riemann-Roch space `L(D) = {f | v_i f ≤ exp (D i) for all i}`. -/
def LD (D : ι →₀ ℤ) : Submodule Fq F := (d.AD D).comap d.const

theorem map_LD (D : ι →₀ ℤ) : (d.LD D).map d.const = d.AD D ⊓ d.Fs := by
  rw [LD, Submodule.map_comap_eq, inf_comm]
  rfl

/-! #### Divisors of functions -/

/-- The divisor of `f` (`0` for `f = 0`): `(div f) i = -log (v_i f)`. -/
noncomputable def div (f : F) : ι →₀ ℤ :=
  Finsupp.ofSupportFinite (fun i => -log (d.v i f)) (by
    by_cases hf : f = 0
    · subst hf; simp
    · refine (d.finite_ne_one f hf).subset fun i hi h1 => hi ?_
      simp [h1])

theorem div_apply (f : F) (i : ι) : d.div f i = -log (d.v i f) := by
  simp [div, Finsupp.ofSupportFinite_coe]

/-! #### The local-to-global index computation -/

/-! #### The axioms and the global index of `A(D) ⊆ A(D')` -/

end Data

end RamanujanPetersson.RR


end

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

variable {Fq F ι : Type*} [Field Fq] [Field F] [Algebra Fq F] (d : Data Fq F ι)

/-! ### Definitions -/

theorem mul_mem_adeles (x : F) {α : ι → F} (hα : α ∈ d.adeles) : (fun i => x * α i) ∈ d.adeles := by
  by_cases hx : x = 0
  · subst hx
    have : (fun i => (0 : F) * α i) = 0 := funext fun i => zero_mul _
    rw [this]; exact d.adeles.zero_mem
  · refine ((d.finite_ne_one x hx).union (d.mem_adeles.1 hα)).subset fun i hi => ?_
    simp only [Set.mem_setOf_eq, map_mul] at hi
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_not] at h
    rw [h.1, one_mul] at hi
    exact absurd hi (not_lt.2 h.2)

/-- Multiplication of repartitions by `x ∈ F`. -/
def mulA (x : F) : d.adeles →ₗ[Fq] d.adeles where
  toFun α := ⟨fun i => x * (α : ι → F) i, d.mul_mem_adeles x α.2⟩
  map_add' α β := by
    apply Subtype.ext; funext i; simp [mul_add]
  map_smul' c α := by
    apply Subtype.ext; funext i; simp

@[simp] theorem mulA_apply (x : F) (α : d.adeles) (i : ι) :
    ((d.mulA x α : d.adeles) : ι → F) i = x * (α : ι → F) i := rfl

/-- The `F`-action on linear forms on the adeles: `(x • ω) α = ω (x α)`. -/
def wsmul (x : F) (ω : Module.Dual Fq d.adeles) : Module.Dual Fq d.adeles := ω ∘ₗ d.mulA x

theorem wsmul_apply (x : F) (ω : Module.Dual Fq d.adeles) (α : d.adeles) :
    d.wsmul x ω α = ω (d.mulA x α) := rfl

theorem wsmul_wsmul (x y : F) (ω : Module.Dual Fq d.adeles) :
    d.wsmul x (d.wsmul y ω) = d.wsmul (y * x) ω := by
  refine LinearMap.ext fun α => ?_
  simp only [wsmul_apply]
  congr 1
  apply Subtype.ext; funext i; simp only [mulA_apply]; ring

theorem one_wsmul (ω : Module.Dual Fq d.adeles) : d.wsmul 1 ω = ω := by
  refine LinearMap.ext fun α => ?_
  simp only [wsmul_apply]
  congr 1
  apply Subtype.ext; funext i; simp only [mulA_apply, one_mul]

theorem zero_wsmul (ω : Module.Dual Fq d.adeles) : d.wsmul 0 ω = 0 := by
  refine LinearMap.ext fun α => ?_
  simp only [wsmul_apply, LinearMap.zero_apply]
  have : d.mulA 0 α = 0 := by apply Subtype.ext; funext i; simp
  rw [this, map_zero]

theorem wsmul_zero (x : F) : d.wsmul x 0 = 0 := rfl

theorem add_wsmul (x y : F) (ω : Module.Dual Fq d.adeles) :
    d.wsmul (x + y) ω = d.wsmul x ω + d.wsmul y ω := by
  refine LinearMap.ext fun α => ?_
  simp only [wsmul_apply, LinearMap.add_apply]
  rw [← map_add]
  congr 1
  apply Subtype.ext; funext i; simp [add_mul]

theorem smul_wsmul (c : Fq) (x : F) (ω : Module.Dual Fq d.adeles) :
    d.wsmul (c • x) ω = c • d.wsmul x ω := by
  refine LinearMap.ext fun α => ?_
  simp only [wsmul_apply, LinearMap.smul_apply]
  rw [← map_smul]
  congr 1
  apply Subtype.ext; funext i; simp

theorem inv_wsmul_wsmul {x : F} (hx : x ≠ 0) (ω : Module.Dual Fq d.adeles) :
    d.wsmul x⁻¹ (d.wsmul x ω) = ω := by
  rw [wsmul_wsmul, mul_inv_cancel₀ hx, one_wsmul]

/-- `x ↦ x • ω` as an `Fq`-linear map. -/
def wsmulL (ω : Module.Dual Fq d.adeles) : F →ₗ[Fq] Module.Dual Fq d.adeles where
  toFun x := d.wsmul x ω
  map_add' x y := d.add_wsmul x y ω
  map_smul' c x := d.smul_wsmul c x ω

@[simp] theorem wsmulL_apply (ω : Module.Dual Fq d.adeles) (x : F) : d.wsmulL ω x = d.wsmul x ω := rfl

theorem wsmulL_injective {ω : Module.Dual Fq d.adeles} (hω : ω ≠ 0) : Function.Injective (d.wsmulL ω) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hx0
  apply hω
  rw [← d.inv_wsmul_wsmul hx0 ω]
  rw [wsmulL_apply] at hx
  rw [hx, wsmul_zero]

/-! ### Weil differentials -/

/-- `Ω(D)`: the linear forms on the adeles vanishing on `A(D) + F` (Weil differentials of
divisor `≥ D`). -/
def Omega (D : ι →₀ ℤ) : Submodule Fq (Module.Dual Fq d.adeles) :=
  ((d.AD D ⊔ d.Fs).comap d.adeles.subtype).dualAnnihilator

end General

/-! ### Results under the axioms -/

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-! ### The divisor of a Weil differential -/

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S3.SB_Core =====
section

/-!
# Stepanov-Bombieri, abstract core (twisted form)

For abstract Riemann-Roch data `d : Data Fq F ι` (RR_A/RR_B), a ring endomorphism `τ` of `F`
moving the valuations along a permutation `π` of the places, a place `P0` with `deg P0 = ℓ(0)`
(rational over the constant field) and `Q0 = p ^ k` (`p` the characteristic of `F`): every
finite set `T` of places such that `τ f ≡ f ^ (Q0 ^ 2)` at `P` for every `P`-integral `f` satisfies
`Q0 * Σ_{P ∈ T, P ≠ P0} deg P ≤ ℓ(0) * (Q0 (Q0 - 1) + Q0 ^ 2 B)`
as soon as `ℓ(0) B ≥ ℓ(0) Q0 + 2g` and `(g + ℓ(0)) ^ 2 < ℓ(0) ^ 2 Q0`.

Proof (Bombieri): `f_a` (`a ∈ S`) elements of `L((Q0-1) P0)` with pairwise distinct pole orders
`a < Q0` at `P0`; the additive map `g ↦ Σ f_a ^ Q0 τ(g_a)` from `L(B P0) ^ S` to
`L(Q0 (Q0-1) P0 + B π(P0))` has a nonzero kernel element (counting); then
`H = Σ f_a ^ Q0 g_a ^ (Q0 ^ 2) = (Σ f_a g_a ^ Q0) ^ Q0` is nonzero (distinct valuations at `P0`),
has its poles at `P0` only and vanishes to order `≥ Q0` on `T`; `deg div H = 0` gives the bound.
No linearity of `τ` over `Fq` is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.ZetaSB

open RR

/-! ### Arithmetic in `ℤᵐ⁰` and `ℤ` -/

/-! ### Divisor helpers -/

section Core

variable {Fq F ι : Type*} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F]

/-! ### Elements with distinct pole orders at `P0` -/

open Classical in
/-- The pole orders `a < n` attained at `P0` by elements of `L(a P0)`. -/
noncomputable def ordSet (d : Data Fq F ι) (P0 : ι) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun a => ∃ f ∈ d.LD (Finsupp.single P0 (a : ℤ)), d.v P0 f = exp (a : ℤ)

open Classical in
/-- A chosen element of `L(a P0)` with pole order exactly `a` at `P0` (`0` if there is none). -/
noncomputable def ordFun (d : Data Fq F ι) (P0 : ι) (a : ℕ) : F :=
  if h : ∃ f ∈ d.LD (Finsupp.single P0 (a : ℤ)), d.v P0 f = exp (a : ℤ) then h.choose else 0

theorem mem_ordSet {d : Data Fq F ι} {P0 : ι} {n a : ℕ} :
    a ∈ ordSet d P0 n ↔ a < n ∧ ∃ f ∈ d.LD (Finsupp.single P0 (a : ℤ)), d.v P0 f = exp (a : ℤ) := by
  classical
  simp [ordSet]

theorem ordFun_spec {d : Data Fq F ι} {P0 : ι} {a : ℕ}
    (h : ∃ f ∈ d.LD (Finsupp.single P0 (a : ℤ)), d.v P0 f = exp (a : ℤ)) :
    ordFun d P0 a ∈ d.LD (Finsupp.single P0 (a : ℤ)) ∧ d.v P0 (ordFun d P0 a) = exp (a : ℤ) := by
  rw [ordFun, dif_pos h]
  exact h.choose_spec

/-! ### The twisted Stepanov-Bombieri bound -/

end Core

end RamanujanPetersson.ZetaSB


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

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

instance isScalarTower_Oinf : IsScalarTower Fq (Oinf Fq) F :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Oinf Fq) (RatFunc Fq) F]
    exact IsScalarTower.algebraMap_apply Fq (RatFunc Fq) F c

/-! ### Norm bridge -/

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

-- ===== S3.SB_Transport =====
section

/-!
# Transport of places along automorphisms of a function field (obligation O1)

`σ : F ≃ₐ[RatFunc Fq] F` restricts to ring automorphisms of `Rfin` and `Rinf`, hence permutes the
places (`placeMap σ`), preserving degrees and valuations: `v_{σ P} (σ f) = v_P f`. These are the
hypotheses `hτ`, `hπ` of `twisted_stepanov` (SB_Core) for `τ = σ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

variable {S : Type*} [CommRing S] [IsDedekindDomain S]
variable {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]

variable (Fq : Type*) [Field Fq] [Fintype Fq] [Algebra Fq S] [Places.FiniteQuot S]

theorem deg_equiv (e : S ≃+* S) (P : HeightOneSpectrum S) :
    Places.deg Fq (HeightOneSpectrum.equivOfRingEquiv e P) = Places.deg Fq P := by
  have hc : Nat.card (S ⧸ (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal) =
      Nat.card (S ⧸ P.asIdeal) :=
    (Nat.card_congr (Ideal.quotientEquiv P.asIdeal _ e (equiv_asIdeal e P)).toEquiv).symm
  rw [Places.card_residue_eq Fq, Places.card_residue_eq Fq] at hc
  exact Nat.pow_right_injective (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) hc

end Generic

section FF

end FF

end RamanujanPetersson.ZetaSB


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

/-- A height-one prime is determined by its order function. -/
theorem hos_ext_ord {S K : Type*} [CommRing S] [IsDedekindDomain S] [Places.FiniteQuot S] [Field K] [Algebra S K]
    [IsFractionRing S K] {P1 P2 : HeightOneSpectrum S}
    (h : ∀ f : K, Places.ord P1 f = Places.ord P2 f) : P1 = P2 := by
  have key : ∀ (P : HeightOneSpectrum S) (r : S), r ≠ 0 →
      (r ∈ P.asIdeal ↔ 0 < Places.ord P (algebraMap S K r)) := by
    intro P r hr
    have hs : Ideal.span {r} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Places.ord_algebraMap P hr, Nat.cast_pos, Places.cnt, Nat.pos_iff_ne_zero,
      Associates.count_ne_zero_iff_dvd hs P.irreducible, Ideal.dvd_span_singleton]
  ext r
  by_cases hr : r = 0
  · simp [hr]
  · rw [key P1 r hr, key P2 r hr, h]

end ExtTools

section Pair

end Pair

section PairFF

end PairFF

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_CP4a_Lift =====
section

/-!
# S4-CP4a, part f4: inertia lifting (`BdryLift`) holds

* `exists_mul_mem_inertia` (abstract, profinite): if `H` acts on `B` with invariants `A'` and `g₁` acts trivially on
  `A' / (P ∩ A')`, then some `g₁ h` (`h ∈ H`) lies in the inertia group of `P`.
* `exists_prime_comap_eq`: lying over along an injective integral algebra map.
* `bdryLift`: `BdryLift A K R0` for every chart ring `R0`: inertia groups of finite levels `L ≤ K_U` at nonzero primes
  are restrictions of inertia groups of boundary primes of the pro-chart.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section AbsLift

end AbsLift

section AbsLiftFix

variable {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [TopologicalSpace G]
  (H : Subgroup G) [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup H]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul H B]

/-- `exists_mul_mem_inertia` with `A' = B^H` (as `FixedPoints.subalgebra`). -/
theorem exists_mul_mem_inertia_fix {R0 : Type*} [CommRing R0] [Algebra R0 B] [SMulCommClass G R0 B]
    (P : Ideal B) [P.IsPrime] (g1 : G) (hg1 : ∀ b : B, (∀ h ∈ H, h • b = b) → g1 • b - b ∈ P) :
    ∃ h ∈ H, ∀ b : B, (g1 * h) • b - b ∈ P := by
  haveI : Algebra.IsInvariant (FixedPoints.subalgebra R0 B H) B H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  obtain ⟨h, hh⟩ := exists_mul_mem_inertia (A' := FixedPoints.subalgebra R0 B H) H P g1
    (fun a => hg1 (a : B) fun σ hσ => (a.2 : ∀ g : H, g • (a : B) = a) ⟨σ, hσ⟩)
  exact ⟨h, h.2, hh⟩

end AbsLiftFix

section Concrete

end Concrete

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_HypC =====
section

/-!
# S4-CP4a, part g3: the place at infinity of `y² = x⁵ + 1`

For `F = Fq(x, y)`, `y² = x⁵ + 1` (`2 ≠ 0` in `Fq`):
* `ord_tF_eq_two`, `deg_infPlace_eq_one`: every place over `x = ∞` has `ord(1/x) = 2` and degree one
  (`w = y/x³` has `w² = (1/x)(1 + 1/x⁵)`, so `ord(1/x)` is even, and `Σ ord(1/x) deg P = 2`);
* `infPlace_eq`: there is exactly one such place; `constField_hyp`: the full constant field is `Fq`;
* `ord_poly`: `ord_∞ a(x) = -2 deg a`; `ord_yF`: `ord_∞ y = -5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.CP4a.Hyp2

open Places ZetaSB

noncomputable section

section Gen

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [FiniteQuot S] {K : Type*} [Field K] [Algebra S K]
  [IsFractionRing S K]

theorem ord_one' (P : HeightOneSpectrum S) : Places.ord P (1 : K) = 0 := by
  simp [Places.ord]

theorem ord_pow' (P : HeightOneSpectrum S) {f : K} (hf : f ≠ 0) (k : ℕ) :
    Places.ord P (f ^ k) = k * Places.ord P f := by
  induction k with
  | zero => rw [pow_zero, ord_one', Nat.cast_zero, zero_mul]
  | succ k ih => rw [pow_succ, Places.ord_mul P (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem one_le_ord_of_mem (P : HeightOneSpectrum S) {a : S} (ha : a ≠ 0) (hP : a ∈ P.asIdeal) :
    1 ≤ Places.ord P (algebraMap S K a) := by
  rw [Places.ord_algebraMap P ha]
  have h : Places.cnt P a ≠ 0 := by
    rw [Places.cnt, Associates.count_ne_zero_iff_dvd
      (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]) P.irreducible, Ideal.dvd_span_singleton]
    exact hP
  omega

end Gen

section Hyp

end Hyp

end

end RamanujanPetersson.CP4a.Hyp2


end

-- ===== S4.Def_RP_JacRRFam_A =====
section

/-!
# Riemann-Roch over an arbitrary constant field, part A (unit S4-JacRRFam)

The abstract repartition calculus of `RamanujanPetersson.RR` (lib/S3/RR_A, RR_B) counts with
`AddSubgroup.relIndex` over a FINITE field.  Here the counting layer is redone over an ARBITRARY
field `K` (for instance a non-perfect function field `K = k(V)`) with the `ℕ∞`-valued codimension
`cd H H' = dim_K H' / (H ∩ H')`.  The definitions of part A of S3 (`Data`, `ball`, `AD`, `adeles`,
`Fs`, `LD`, `ell`, `div`, `degD`) are reused unchanged.

Main results: the codimension calculus (`cd_add`, `cd_split`, `cd_comap`, `cd_map_of_injective`,
`cd_eq_zero_iff`, `cd_of_le_fd`, `fd_of_cd`), the axioms `Data.AxiomsK0` / `Data.AxiomsK`
(local index `cd (ball i n) (ball i (n+1)) = deg i`), and the global index computation
`cd_AD_le`, `finite_LDK`, `ell_sub_leK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero Module

namespace RamanujanPetersson.RR

/-! ### The codimension of two subspaces -/

section Codim

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem cd_map_of_injective {W : Type*} [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (hf : Function.Injective f) (H H' : Submodule K V) : cd (H.map f) (H'.map f) = cd H H' := by
  rw [← cd_comap, Submodule.comap_map_eq_of_injective hf]

theorem cd_eq_zero_iff {H H' : Submodule K V} : cd H H' = 0 ↔ H' ≤ H := by
  rw [cd_eq_map, Cardinal.toENat_eq_zero, Submodule.rank_eq_zero, ← LinearMap.le_ker_iff_map,
    Submodule.ker_mkQ]

/-- Additivity of codimension along `H1 ≤ H2 ≤ H3`. -/
theorem cd_add {H1 H2 H3 : Submodule K V} (h12 : H1 ≤ H2) (h23 : H2 ≤ H3) :
    cd H1 H2 + cd H2 H3 = cd H1 H3 := by
  rw [cd_eq_map, cd_eq_map, cd_eq_map]
  have hq : H1 ≤ H2.comap LinearMap.id := by rw [Submodule.comap_id]; exact h12
  set φ : (V ⧸ H1) →ₗ[K] (V ⧸ H2) := H1.mapQ H2 LinearMap.id hq
  set S := H3.map H1.mkQ with hS
  have hr : LinearMap.range (φ.domRestrict S) = H3.map H2.mkQ := by
    rw [LinearMap.range_domRestrict, hS, ← Submodule.map_comp, Submodule.mapQ_mkQ,
      LinearMap.comp_id]
  have hk : LinearMap.ker (φ.domRestrict S) = (H2.map H1.mkQ).comap S.subtype := by
    rw [LinearMap.ker_domRestrict, Submodule.ker_mapQ, Submodule.comap_id]
  have hle : H2.map H1.mkQ ≤ S := Submodule.map_mono h23
  have h := LinearMap.rank_range_add_rank_ker (φ.domRestrict S)
  rw [hr, hk, (Submodule.comapSubtypeEquivOfLe hle).rank_eq] at h
  rw [← h, map_add, add_comm]

/-- `cd H H' = cd (H ⊓ C) (H' ⊓ C) + cd (H ⊔ C) (H' ⊔ C)` for `H ≤ H'`. -/
theorem cd_split {H H' : Submodule K V} (C : Submodule K V) (h : H ≤ H') :
    cd H H' = cd (H ⊓ C) (H' ⊓ C) + cd (H ⊔ C) (H' ⊔ C) := by
  have h1 : H ≤ H ⊔ (H' ⊓ C) := le_sup_left
  have h2 : H ⊔ (H' ⊓ C) ≤ H' := sup_le h inf_le_left
  rw [← cd_add h1 h2]
  congr 1
  · rw [cd_sup_left, ← cd_inf_right H (H' ⊓ C), ← inf_assoc, inf_eq_left.2 h]
  · have hmod : H ⊔ (H' ⊓ C) = (H ⊔ C) ⊓ H' := by rw [inf_comm]; exact (sup_inf_assoc_of_le C h).symm
    rw [hmod, cd_inf_right, ← cd_sup_left (H ⊔ C) H']
    congr 1
    apply le_antisymm
    · exact sup_le (sup_le (h.trans le_sup_left) le_sup_right) le_sup_left
    · exact sup_le le_sup_right (le_sup_right.trans le_sup_left)

end Codim

/-! ### The axioms over an arbitrary field and the global index -/

namespace Data

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacRRFam_C =====
section

/-!
# Places over an arbitrary field, part C: dimensions of quotients of Dedekind domains

For a Dedekind domain `S` that is an algebra over a field `K`, `dq K I = dim_K (S ⧸ I)` (in `ℕ∞`)
is additive on products of nonzero ideals (`dq_mul`), so `dim_K S/(a) = Σ_P cnt_P(a) deg P`
(`finrank_quot_span`). This replaces the cardinality counting of S3-Places (which needs a finite
field). Also: `dim_K Oinf/(y) = -intDegree y` for the valuation ring at infinity of `K(x)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.PlacesK

open RamanujanPetersson.RR (cd cd_add cd_sup_left cd_comap cd_eq_zero_iff cd_eq_map)
open RamanujanPetersson.Places (Oinf ord cnt ord_algebraMap mem_Oinf_iff' X_ne_zero')

section DimQuot

variable (K : Type*) [Field K] {S : Type*} [CommRing S] [Algebra K S]

variable {K}

theorem dq_eq_rank (I : Ideal S) : dq K I = Cardinal.toENat (Module.rank K (S ⧸ I)) := by
  unfold dq
  rw [cd_eq_map, Submodule.map_top, Submodule.range_mkQ, rank_top,
    (Submodule.Quotient.restrictScalarsEquiv K I).rank_eq]

variable [IsDedekindDomain S]

theorem dq_mul_prime {I P : Ideal S} (hI' : I ≠ ⊥) (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    dq K (I * P) = dq K I + dq K P := by
  have hI : I ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hmax : P.IsMaximal := hP.isMaximal hP0
  have hle : I * P ≤ I := Ideal.mul_le_left
  have hlt : I * P < I := by
    refine lt_of_le_of_ne hle fun h => hP.ne_top ?_
    have h2 : I * P = I * ⊤ := by rw [Ideal.mul_top]; exact h
    exact mul_left_cancel₀ hI h2
  obtain ⟨x, hxI, hxIP⟩ := SetLike.exists_of_lt hlt
  have hsup : Ideal.span {x} ⊔ I * P = I := by
    have hJle : Ideal.span {x} ⊔ I * P ≤ I :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 hxI) hle
    obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.2 hJle
    have hPQ : P ≤ Q := by
      have h1 : I * Q ∣ I * P := Ideal.dvd_iff_le.2 (le_sup_right.trans hQ.le)
      exact Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left hI).1 h1)
    by_cases hQt : Q = ⊤
    · rw [hQ, hQt, Ideal.mul_top]
    · have hPQ' := hmax.eq_of_le hQt hPQ
      have hx' : x ∈ Ideal.span {x} ⊔ I * P :=
        Submodule.mem_sup_left (Ideal.mem_span_singleton_self x)
      rw [hQ, ← hPQ'] at hx'
      exact absurd hx' hxIP
  -- the `K`-linear map `s ↦ x * s`
  set φ : S →ₗ[K] S := LinearMap.mulLeft K x with hφ
  have hrange : I.restrictScalars K = (I * P).restrictScalars K ⊔ LinearMap.range φ := by
    apply le_antisymm
    · intro y hy
      have hy' : y ∈ Ideal.span {x} ⊔ I * P := hsup.symm ▸ hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy'
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [add_comm]
      exact Submodule.add_mem_sup hb ⟨s, by simp [hφ, mul_comm]⟩
    · refine sup_le (fun y hy => hle hy) ?_
      rintro _ ⟨s, rfl⟩
      exact I.mul_mem_right s hxI
  have hcomap : ((I * P).restrictScalars K).comap φ = P.restrictScalars K := by
    ext s
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, hφ, LinearMap.mulLeft_apply]
    constructor
    · intro hs
      by_contra hsP
      obtain ⟨t, i, hi, hti⟩ := hmax.exists_inv hsP
      apply hxIP
      have e : x = t * (x * s) + x * i := by
        calc x = x * (t * s + i) := by rw [hti, mul_one]
          _ = t * (x * s) + x * i := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ t hs) (Ideal.mul_mem_mul hxI hi)
    · intro hs
      exact Ideal.mul_mem_mul hxI hs
  have h12 : (I * P).restrictScalars K ≤ I.restrictScalars K := fun y hy => hle hy
  unfold dq
  rw [← cd_add h12 le_top, add_comm]
  congr 1
  rw [hrange, cd_sup_left, LinearMap.range_eq_map, ← cd_comap, hcomap]

end DimQuot

end RamanujanPetersson.PlacesK


end

-- ===== S4.Def_RP_JacSymA_A =====
section

/-!
# S4-JacSymA, file A: the coordinate ring of `X^g`, the `S_g`-action and the chart `Sym^g`

For a commutative `k`-algebra `B` (the coordinate ring of an affine chart `X = Spec B` of a curve), the coordinate
ring of `X^g` is the tensor power `XPow k B g = ⨂[k] _ : Fin g, B`. The symmetric group `S_g = Perm (Fin g)` acts by
permuting the tensor factors, and the affine chart of `Sym^g X` is `Spec (SymRing k B g)` with
`SymRing k B g = (⨂ B)^(S_g)`. A `g`-tuple of `k`-points of `B` is the same as a `k`-point of `XPow k B g`.
-/

set_option autoImplicit false

open scoped TensorProduct

namespace RamanujanPetersson.JacSym

variable (k : Type*) [CommRing k] (B : Type*) [CommRing B] [Algebra k B] (g : ℕ)

variable {k B g}

/-- `S_g` acts on `X^g` by ring automorphisms. -/
noncomputable instance : MulSemiringAction (Equiv.Perm (Fin g)) (XPow k B g) where
  smul σ x := permHom σ x
  one_smul x := by
    change permHom 1 x = x
    rw [permHom_one]; rfl
  mul_smul σ τ x := by
    change permHom (σ * τ) x = permHom σ (permHom τ x)
    rw [permHom_mul]; rfl
  smul_zero σ := map_zero (permHom σ)
  smul_add σ := map_add (permHom σ)
  smul_one σ := map_one (permHom σ)
  smul_mul σ := map_mul (permHom σ)

/-! ### `k`-points of `X^g` are `g`-tuples of `k`-points of `X` -/

end RamanujanPetersson.JacSym


end

-- ===== S4.Def_RP_JacLaw_Good =====
section

/-!
# S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`

`NuData K F d` fixes, for `N = d + g`: an effective divisor `Hn` at infinity of degree `N`, a basis `h` of
`V_N = L(Hn) ∩ B`, test elements `χ`, an index `l0`, functionals `lam P'` killing `L(Hn - P')`, a divisor `H` at infinity
with elements `e_1..e_N ∈ L(H)`, and `w0 ∈ B`. The element `good ∈ Sym^d(B)` is the product of the
kernel coordinate `l0`, the `lam` values, `Δ_1` and the resultant of `Δ_{X - w0}` with its derivative.
At a point `y` of `Sym^d` with `y good ≠ 0`, the section `s = sec y` (the kernel line of `L(Hn - A)`)
has exact pole divisor `Hn` and `N` simple zeros, among them the `d` distinct points of `A`
(`zero_spec`, `map_det`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Abs

/-! Abstract wrappers: over an abstract `B` the `Module.Free` instances on subspaces and quotients are found at once
(over `Places.Rfin K F` instance search fails or times out), so finiteness enters as an explicit argument. -/

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- **Zero set from a resultant.** If `P w = u w * charpoly(w on B/(s))` for all `w` and `P w0` is coprime to its
derivative (resultant `≠ 0`), then `s` has exactly `N = dim B/(s)` zeros and they diagonalise every `w`. -/
theorem exists_zeroSet_of_res [IsAlgClosed k] (s : B) (hfin : Module.Finite k (B ⧸ Ideal.span {s})) {N : ℕ}
    (hN : finrank k (B ⧸ Ideal.span {s}) = N) (P : B → k[X]) (u : B → k)
    (hP : ∀ w, P w = C (u w) * LinearMap.charpoly (Algebra.lmul k (B ⧸ Ideal.span {s})
      (Ideal.Quotient.mkₐ k (Ideal.span {s}) w)))
    (w0 : B) (hres : resultant (P w0) (derivative (P w0)) N N ≠ 0) :
    ∃ Z : Finset (B →ₐ[k] k), (∀ φ, φ ∈ Z ↔ φ s = 0) ∧ Z.card = N ∧
      ∀ w, P w = C (u w) * ∏ φ ∈ Z, (X - C (φ w)) := by
  set χ0 := LinearMap.charpoly (Algebra.lmul k (B ⧸ Ideal.span {s}) (Ideal.Quotient.mkₐ k (Ideal.span {s}) w0))
    with hχ0
  have hsep : χ0.Separable := by
    have hdeg : χ0.natDegree = N := by rw [hχ0, LinearMap.charpoly_natDegree, hN]
    have hmon : χ0.Monic := LinearMap.charpoly_monic _
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [eq_one_of_monic_natDegree_zero hmon (hdeg.trans h0)]; exact separable_one
    have hp : P w0 = C (u w0) * χ0 := hP w0
    have hpdeg : (P w0).natDegree ≤ N := by rw [hp]; exact (natDegree_C_mul_le _ _).trans hdeg.le
    obtain ⟨Q1, Q2, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant (m := N) (n := N) (P w0) (derivative (P w0))
      hpdeg ((natDegree_derivative_le (P w0)).trans (by omega)) (Or.inl hpos.ne')
    set r := resultant (P w0) (derivative (P w0)) N N
    have hcop : IsCoprime (P w0) (derivative (P w0)) := by
      refine ⟨C r⁻¹ * Q1, C r⁻¹ * Q2, ?_⟩
      calc C r⁻¹ * Q1 * P w0 + C r⁻¹ * Q2 * derivative (P w0) =
            C r⁻¹ * (P w0 * Q1 + derivative (P w0) * Q2) := by ring
        _ = 1 := by rw [hPQ, ← C_mul, inv_mul_cancel₀ hres, C_1]
    have hs : (P w0).Separable := hcop
    rw [hp] at hs
    exact hs.of_mul_right
  obtain ⟨Z, hZ, hcard, hchar⟩ := exists_zeroSet s w0 hsep
  exact ⟨Z, hZ, hcard.trans hN, fun w => by rw [hP w, hchar w]⟩

end Abs

section Good

namespace NuData

end NuData

end Good

end RamanujanPetersson.JacLaw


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

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]

theorem ord_hosEquiv {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
    [IsFractionRing B L] (σ : B ≃+* B) (σL : L ≃+* L)
    (hσ : ∀ b, algebraMap B L (σ b) = σL (algebraMap B L b)) (w : HeightOneSpectrum B) (x : L) :
    Places.ord (hosEquiv σ w) x = Places.ord w (σL x) := by
  unfold Places.ord
  rw [show hosEquiv σ w = pullH σ w from rfl, valuation_pullH σ σL hσ w x]

end Generic

section Frob

end Frob

section Transport

end Transport

section SigPl

end SigPl

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrO =====
section

/-!
# S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified

* generic: `ord_liesOver_mul` (`ord_w (x) = e(w | v) · ord_v x` for `w` over `v`, from Mathlib `valuation_liesOver`);
* `ord_contFinB_mul`, `ord_contInfB_mul` (the same for the contraction to a level);
* `placeOrd_inl_bar/inr_bar` (`Place.ord` on `F-bar`, which has no `Fintype` constants);
* **`ord_contFinB`, `ord_contInfB`, `ord_contB`**: `ord_{contB j P} f = ord_P f` for `f ∈ F_{lev j}` (a uniformizer of
  `P` lies in some level `M`, forcing `e = 1` there, and the levels are unramified over each other).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section GenOrd

variable {A K : Type*} (L : Type*) {B : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
  [Module.IsTorsionFree A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]

theorem ord_liesOver_mul (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
    (x : K) : Places.ord w (algebraMap K L x) = (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * Places.ord v x := by
  simp only [Places.ord]
  rw [← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow, nsmul_eq_mul, mul_neg]

end GenOrd

section Unram

end Unram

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

variable {L : Type*} [Field L] {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra L A]

/-- A place all of whose residues are constants has degree `1`. -/
theorem deg_eq_one_of_const (P : HeightOneSpectrum A)
    (h : ∀ y : A, ∃ l : L, y - algebraMap L A l ∈ P.asIdeal) : Places.deg L P = 1 := by
  haveI := P.isPrime
  have hs : Function.Surjective (algebraMap L (A ⧸ P.asIdeal)) := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨l, hl⟩ := h y
    refine ⟨l, ?_⟩
    rw [IsScalarTower.algebraMap_apply L A (A ⧸ P.asIdeal), Ideal.Quotient.algebraMap_eq, eq_comm, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hl
  have hb : Function.Bijective (Algebra.linearMap L (A ⧸ P.asIdeal)) :=
    ⟨(algebraMap L (A ⧸ P.asIdeal)).injective, hs⟩
  rw [Places.deg, ← (LinearEquiv.ofBijective _ hb).finrank_eq, Module.finrank_self]

end GenDeg

section Gen

end Gen

section DegOne

end DegOne

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_CoreB_Triv =====
section

/-!
# Core B, O2: the genus 0 case

* `degreeDataOfSubsingleton`: on a trivial group the constant degree `1` is degree data of genus `0`.
* `subsingleton_Pic0K_of_genus_zero`: for `g = 0` the group `Pic⁰(F / K)` is trivial.
* `subsingleton_PicBar0_of_genus_zero`: if `genusFK (kbar) (Fbar) = 0` then `PicBar0 Ω hk` is trivial.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CoreB

open RamanujanPetersson.JacAlg

/-- On a trivial group the constant degree `1` is degree data of genus `0`. -/
def degreeDataOfSubsingleton {A : Type*} [AddCommGroup A] [Subsingleton A] (π : Module.End ℤ A)
    (p : ℕ) : DegreeData π 0 p where
  deg _ := 1
  deg_one := rfl
  deg_mul _ _ := rfl
  deg_natCast n := by simp
  deg_poly _ _ := ⟨1, by simp, fun _ => by simp⟩
  deg_eq_zero_iff F := by
    constructor
    · intro h; exact absurd h one_ne_zero
    · intro h; exact (h (Set.toFinite _)).elim
  deg_eq_card_ker F _ := by
    have : Subsingleton (LinearMap.ker (aeval π F)) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact (Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩).symm

theorem degreeDataOfSubsingleton_deg {A : Type*} [AddCommGroup A] [Subsingleton A]
    (π : Module.End ℤ A) (p : ℕ) (F : ℤ[X]) : (degreeDataOfSubsingleton π p).deg F = 1 := rfl

section Pic0K

open RamanujanPetersson.JacComplete RamanujanPetersson.RR

end Pic0K

section PicBar0

open RamanujanPetersson.JacComplete RamanujanPetersson.JacFrob RamanujanPetersson.RR
open RamanujanPetersson.PicDescent RamanujanPetersson.Places

end PicBar0

end RamanujanPetersson.CoreB


end

-- ===== S4.Def_RP_Cone_ResBdry =====
section

/-!
# S4-PD (4), E4B part 3c: exact boundary residue degrees at a constant extension of a level

S3 setting: a function field `F / 𝔽_q`, the chart `(Rfin, F, Rinf)` and a finite level `L ≤ K_U`.
* `hasFiniteQuotients_of_finiteQuot`: the S3 finiteness class gives Mathlib's `Ring.HasFiniteQuotients`.
* `finite_card_quot_sup`: `card_quot_sup_le` together with finiteness of the residue field.
* `exists_bdry_pow`: one `m0 > 0` with `y ^ (q ^ (m0 j)) ≡ y` modulo every boundary prime of `L`.
* `exists_prim_sup`: a level containing `K(𝔽_{p^(e m)})` contains a primitive `(q^m - 1)`-th root of unity.
* (`card_bdry_sup`, exact boundary degrees, is in `Def_RP_Cone_ResBdry2`.)
* `card_fin_level`: every finite residue field of a level containing `𝔽_{q^m}` has `q^(m k)` elements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

theorem hasFiniteQuotients_of_finiteQuot {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Places.FiniteQuot S] : Ring.HasFiniteQuotients S where
  finiteQuotient {I} hI := by
    obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have := Places.FiniteQuot.finite (S := S) a ha0
    exact Finite.of_surjective _
      (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).mpr haI))

section Chart

end Chart

section Level

end Level

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_GOS_B_Cot =====
section

/-!
# S4-GOS-B, part Cot: abstract cotrace data between two `RR.Data` (Riemann-Hurwitz, O2a)

A `Cotrace dK dL` packages the place map `pr : ιL → ιK` (with a section), ramification indices `e`,
the different exponents `d ≥ 0`, a `K`-linear trace `tr : L → K`, and the local facts
F2 (`trace_le`), F4 (`trace_sharp`), R (`resid`) and fibrewise approximation (`approx`).
Here: the conorm `con`, the semilocal adeles `S` (constant on fibres), the trace `Tfun` on them, and
* `Tfun_mem_AD`: `α ∈ S ∩ A_L(con D + d) → T α ∈ A_K(D)`;
* `Tfun_mem_adeles`: `α ∈ S → T α ∈ adeles_K`;
* `exists_S_sub_mem_AD` (F1): every adele of `L` is `s + a` with `s ∈ S`, `a ∈ A_L(E)`.
-/

set_option autoImplicit false

noncomputable section

open WithZero RamanujanPetersson.RR

namespace RamanujanPetersson.GOS

variable {Fq K L ιK ιL : Type*} [Field Fq] [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
  [Algebra K L]

namespace Cotrace

variable {dK : Data Fq K ιK} {dL : Data Fq L ιL} (c : Cotrace dK dL)

/-- Semilocal adeles: adeles of `L` constant on the fibres of `pr`. -/
def S : Submodule Fq (ιL → L) where
  carrier := {α | α ∈ dL.adeles ∧ ∀ Q, α Q = α (c.sec (c.pr Q))}
  add_mem' {a b} ha hb := ⟨dL.adeles.add_mem ha.1 hb.1, fun Q => by
    show a Q + b Q = a _ + b _
    rw [← ha.2 Q, ← hb.2 Q]⟩
  zero_mem' := ⟨dL.adeles.zero_mem, fun _ => rfl⟩
  smul_mem' r a ha := ⟨dL.adeles.smul_mem r ha.1, fun Q => by
    show r • a Q = r • a _
    rw [← ha.2 Q]⟩

theorem mem_S {α : ιL → L} : α ∈ c.S ↔ α ∈ dL.adeles ∧ ∀ Q, α Q = α (c.sec (c.pr Q)) := Iff.rfl

end Cotrace

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_Deg =====
section

/-!
# S4-GOS-B, part Deg: the fundamental identity in degree form

For `A → B` as in `Def_RP_GOS_B_Loc` with compatible `Fq`-algebra structures and `P : HOS A`:
`Σ_{Q | P} e_Q deg Q = [L : K] deg P` (`deg` = `Places.deg Fq`, `e_Q = ramificationIdx'`).
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero

namespace RamanujanPetersson.GOS

section Deg

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (A : Type*) {K L : Type*} {B : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
  [Module.IsTorsionFree A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable [Module.Finite A B] [Algebra.IsIntegral A B]
variable [Algebra Fq A] [Algebra Fq B] [IsScalarTower Fq A B]

omit [Fintype Fq] [Module.IsTorsionFree A B] [Module.Finite A B] in
theorem deg_eq_mul_inertiaDeg (P : HeightOneSpectrum A) (Q : HeightOneSpectrum B) (hQ : Q.under A = P) :
    Places.deg Fq Q = Places.deg Fq P * Ideal.inertiaDeg' P.asIdeal Q.asIdeal := by
  have := P.isMaximal
  have := Q.isMaximal
  have hl : Q.asIdeal.LiesOver P.asIdeal := (liesOver_iff_under_eq A P Q).2 hQ
  rw [Ideal.inertiaDeg'_algebraMap]
  have : IsScalarTower Fq (A ⧸ P.asIdeal) (B ⧸ Q.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply Fq A B]
      rfl
  let : Field (A ⧸ P.asIdeal) := Ideal.Quotient.field _
  have : Module.Free (A ⧸ P.asIdeal) (B ⧸ Q.asIdeal) := Module.Free.of_divisionRing _ _
  exact (Module.finrank_mul_finrank Fq (A ⧸ P.asIdeal) (B ⧸ Q.asIdeal)).symm

include K L in
set_option linter.deprecated false in
theorem sum_under_eq_deg (P : HeightOneSpectrum A) :
    ∑ Q ∈ (finite_under_eq A (B := B) P).toFinset,
      ((Q.under A).asIdeal.ramificationIdx' Q.asIdeal : ℤ) * (Places.deg Fq Q : ℤ) =
    (Module.finrank K L : ℤ) * Places.deg Fq P := by
  classical
  have := P.isMaximal
  have hsum := Ideal.sum_ramification_inertia B K L P.ne_bot
  have himg : (finite_under_eq A (B := B) P).toFinset.image (fun Q => Q.asIdeal) =
      IsDedekindDomain.primesOverFinset P.asIdeal B := by
    ext I
    rw [Finset.mem_image, IsDedekindDomain.mem_primesOverFinset_iff P.ne_bot]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      have hu : Q ∈ {Q : HeightOneSpectrum B | Q.under A = P} := (Set.Finite.mem_toFinset _).1 hQ
      exact ⟨Q.isPrime, (liesOver_iff_under_eq A P Q).2 hu⟩
    · rintro ⟨hI, hIP⟩
      have hI0 : I ≠ ⊥ := by
        rintro rfl
        apply P.ne_bot
        rw [hIP.over]
        exact Ideal.comap_bot_of_injective _ (algebraMap_injective' A (K := K) (L := L))
      refine ⟨⟨I, hI, hI0⟩, (Set.Finite.mem_toFinset _).2 ?_, rfl⟩
      exact (liesOver_iff_under_eq A P ⟨I, hI, hI0⟩).1 hIP
  rw [← himg, Finset.sum_image (fun Q _ Q' _ h => HeightOneSpectrum.ext h)] at hsum
  calc ∑ Q ∈ (finite_under_eq A (B := B) P).toFinset,
        ((Q.under A).asIdeal.ramificationIdx' Q.asIdeal : ℤ) * (Places.deg Fq Q : ℤ)
      = ∑ Q ∈ (finite_under_eq A (B := B) P).toFinset,
        (Places.deg Fq P : ℤ) * ((P.asIdeal.ramificationIdx' Q.asIdeal *
          Ideal.inertiaDeg' P.asIdeal Q.asIdeal : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        have hu : Q ∈ {Q : HeightOneSpectrum B | Q.under A = P} := (Set.Finite.mem_toFinset _).1 hQ
        replace hu : Q.under A = P := hu
        rw [deg_eq_mul_inertiaDeg Fq A P Q hu, hu]
        push_cast; ring
    _ = (Module.finrank K L : ℤ) * Places.deg Fq P := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, hsum, mul_comm]

end Deg

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_B_PlKc =====
section

/-!
# S4-GOS-B, part PlKc: a function field over `𝔽_q` and over its full constant field `k_E` (O6d glue)

`d := [k_E : 𝔽_q]`.
* `plKc`: places over `k_E` ≃ places over `𝔽_q` (`R_fin`, `R_∞` do not see the constant field);
  `ffv_plKc` (same valuations), `deg_plKc` (`deg_{𝔽_q} = d · deg_{k_E}`);
* **`genusF_Kc`**: `g(E/𝔽_q) = d · g(E/k_E)`;
* **`numPoints_Kc`**: `N_m(E/𝔽_q) = [d ∣ m] d N_{m/d}(E/k_E)` (as `dil d`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places Lefschetz RR

/-- Degrees under a ring isomorphism of the coordinate rings of two bases `Fq ⊆ k`. -/
theorem deg_equivOfRingEquiv {Fq k S1 S2 : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Algebra Fq k]
    [CommRing S1] [CommRing S2] [Algebra Fq S1] [Algebra k S2] (e : S2 ≃+* S1) (P : HeightOneSpectrum S2)
    [Finite (S1 ⧸ (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal)] [Finite (S2 ⧸ P.asIdeal)] :
    deg Fq (HeightOneSpectrum.equivOfRingEquiv e P) = Module.finrank Fq k * deg k P := by
  classical
  let _ : Fintype (S1 ⧸ (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal) := Fintype.ofFinite _
  let _ : Fintype (S2 ⧸ P.asIdeal) := Fintype.ofFinite _
  have hI : (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal = P.asIdeal.map (e : S2 →+* S1) :=
    Ideal.comap_symm e
  have hiso : S2 ⧸ P.asIdeal ≃+* S1 ⧸ (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal :=
    Ideal.quotientEquiv _ _ e hI
  have h1 := Module.card_eq_pow_finrank (K := Fq) (V := S1 ⧸ (HeightOneSpectrum.equivOfRingEquiv e P).asIdeal)
  have h2 := Module.card_eq_pow_finrank (K := k) (V := S2 ⧸ P.asIdeal)
  have h3 := Module.card_eq_pow_finrank (K := Fq) (V := k)
  rw [← Fintype.card_congr hiso.toEquiv, h2, h3, ← pow_mul] at h1
  exact (Nat.pow_right_injective (Fintype.one_lt_card (α := Fq)) h1).symm

section PlKc

end PlKc

end

end RamanujanPetersson.GOS


end


