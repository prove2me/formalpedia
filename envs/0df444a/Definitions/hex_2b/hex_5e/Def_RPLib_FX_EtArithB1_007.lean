-- Prove2me | Definitions.hex_2b.hex_5e.Def_RPLib_FX_EtArithB1_007
-- name    : RPLib_FX_EtArithB1_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:52:59.016861+00:00
-- url     : https://prove2.me/theorems/2b5e3514-10c1-559b-a25a-6e9c926e91c5
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 007
-- statement:
--   File 007 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
--   * `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
--   * `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--   * `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
--   * `S4.Def_RP_EtArith_B1_SpConj`: S4-EtArith-B1 (8) FrobW, step F2a: specialization morphisms for conjugate primes
--   * `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
--   * `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
--   * `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_b5.hex_e5.Def_RPLib_FX_EtArithB1_005

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 007

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_ResFld`: S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure
* `S4.Def_RP_EtCompact_GenAlg`: (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
* `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
* `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
* `S4.Def_RP_EtArith_B1_SpConj`: S4-EtArith-B1 (8) FrobW, step F2a: specialization morphisms for conjugate primes
* `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
* `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
* `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime] (P : StandardEtalePair A)

/-- HEADLINE (C1): existence and uniqueness of the specialization lift of a standard etale point. -/
theorem existsUnique_hasMap [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) :
    ∃! x : integralClosure A Ω, P.HasMap (x : Ω) ∧ Ideal.Quotient.mk 𝔓 x = w P.X := by
  haveI := nontriv 𝔓
  have hw : P.HasMap (w P.X) := StandardEtalePair.hasMap_X.map w
  have hwd := hw.isUnit_derivative_f
  have hmk : ∀ (y : integralClosure A Ω) (q : A[X]),
      Ideal.Quotient.mk 𝔓 (aeval y q) = aeval (Ideal.Quotient.mk 𝔓 y) q := fun y q => by
    rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_algHom_apply]
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (w P.X)
  have hcf : aeval c P.f ∈ 𝔓 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, hc]; exact hw.1
  have hd : ∀ y : integralClosure A Ω, Ideal.Quotient.mk 𝔓 y = w P.X →
      aeval y (derivative P.f) ∉ 𝔓 := fun y hy h => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk, hy] at h
    rw [h] at hwd
    exact not_isUnit_zero hwd
  obtain ⟨a, ha, hac⟩ := exists_root_lift 𝔓 P.monic_f c hcf (hd c hc)
  have hamk : Ideal.Quotient.mk 𝔓 a = w P.X := by
    rw [← hc]; exact Ideal.Quotient.eq.mpr hac
  have hval : ∀ (y : integralClosure A Ω) (q : A[X]), ((aeval y q : integralClosure A Ω) : Ω) =
      aeval (y : Ω) q := fun y q => coe_aeval _ y q
  refine ⟨a, ⟨⟨?_, ?_⟩, hamk⟩, ?_⟩
  · rw [← hval, ha]; rfl
  · rw [← hval]
    refine Ne.isUnit (ne_zero_of_isUnit_mk 𝔓 ?_)
    rw [hmk, hamk]; exact hw.2
  · rintro y ⟨hy, hymk⟩
    have hyf : aeval y P.f = 0 := Subtype.ext (by rw [hval]; exact hy.1)
    have hya : y - a ∈ 𝔓 := Ideal.Quotient.eq.mp (hymk.trans hamk.symm)
    refine (root_eq_of_sub_mem 𝔓 (P.f.map (algebraMap A (integralClosure A Ω))) ?_ ?_ hya ?_).symm
    · rw [eval_map_algebraMap]; exact ha
    · rw [eval_map_algebraMap]; exact hyf
    · rw [derivative_map, eval_map_algebraMap]; exact hd a hamk

/-- The specialization lift `ψ : P.Ring →ₐ[A] Ω` of `w`. -/
def specLiftX [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) : integralClosure A Ω :=
  (existsUnique_hasMap 𝔓 P w).exists.choose

theorem specLiftX_spec [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) :
    P.HasMap (specLiftX 𝔓 P w : Ω) ∧ Ideal.Quotient.mk 𝔓 (specLiftX 𝔓 P w) = w P.X :=
  (existsUnique_hasMap 𝔓 P w).exists.choose_spec

/-- The specialization lift as an algebra map. -/
def specLift [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) : P.Ring →ₐ[A] Ω :=
  P.lift _ (specLiftX_spec 𝔓 P w).1

theorem specLift_X [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓) :
    specLift 𝔓 P w P.X = specLiftX 𝔓 P w :=
  P.lift_X _ _

/-- Uniqueness of the specialization lift. -/
theorem specLift_unique [IsSepClosed Ω] (w : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓)
    (ψ : P.Ring →ₐ[A] Ω) (x : integralClosure A Ω) (hx : (x : Ω) = ψ P.X)
    (hxw : Ideal.Quotient.mk 𝔓 x = w P.X) : ψ = specLift 𝔓 P w := by
  have hψ : P.HasMap (x : Ω) := hx ▸ StandardEtalePair.hasMap_X.map ψ
  have h := (existsUnique_hasMap 𝔓 P w).unique ⟨hψ, hxw⟩ (specLiftX_spec 𝔓 P w)
  apply StandardEtalePair.hom_ext
  rw [← hx, specLift_X, h]

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_ResFld =====
section

/-!
# S4-EtCompact, O9c (b2) step C2a: the residue field at a prime of the integral closure

`B = integralClosure A Ω` for a field `Ω`, `𝔓` a prime of `B`, and `κ` an algebraically closed field with
`A → κ` onto and kernel `𝔓 ∩ A` (the geometric point of a closed point with algebraically closed residue field).
* `algebraMap_quot_surjective`: `A → B ⧸ 𝔓` is onto; `quotEquiv : κ ≃ₐ[A] B ⧸ 𝔓`.
* `galB_sub_mem`: an automorphism preserving `𝔓` acts trivially modulo `𝔓` (decomposition = inertia).
* `genLift P hκ hker w̄ : P.Ring →ₐ[A] Ω`: the lift of a `κ`-point of a standard etale algebra (C1 + C2a), with
  `genLift_fixed` (fixed by the decomposition group of `𝔓`) and `genLift_unique`.
* `exists_prime_over`: lying over for `A ⊆ Ω`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]

variable {κ : Type u} [Field κ] [Algebra A κ]

/-- The residue field `κ` is `B ⧸ 𝔓`, as `A`-algebras. -/
def quotEquiv [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω))) :
    κ ≃ₐ[A] integralClosure A Ω ⧸ 𝔓 :=
  (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A κ) hκ).symm.trans
    ((Ideal.quotientEquivAlgOfEq A (hker.trans (ker_quot 𝔓).symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A (integralClosure A Ω ⧸ 𝔓))
        (algebraMap_quot_surjective 𝔓 hκ hker.le)))

variable (P : StandardEtalePair A)

/-- The generic lift at `𝔓` of a `κ`-point `w` of a standard etale algebra. -/
def genLift [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) : P.Ring →ₐ[A] Ω :=
  specLift 𝔓 P ((quotEquiv 𝔓 hκ hker).toAlgHom.comp w)

/-- The generic lift sends `X` into `B`, to a lift of `w X`. -/
theorem genLift_X [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) :
    ∃ x : integralClosure A Ω, (x : Ω) = genLift 𝔓 P hκ hker w P.X ∧
      Ideal.Quotient.mk 𝔓 x = quotEquiv 𝔓 hκ hker (w P.X) :=
  ⟨specLiftX 𝔓 P _, (specLift_X 𝔓 P _).symm, (specLiftX_spec 𝔓 P _).2⟩

/-- Uniqueness of the generic lift. -/
theorem genLift_unique [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) (ψ : P.Ring →ₐ[A] Ω) (x : integralClosure A Ω) (hx : (x : Ω) = ψ P.X)
    (hxw : Ideal.Quotient.mk 𝔓 x = quotEquiv 𝔓 hκ hker (w P.X)) : ψ = genLift 𝔓 P hκ hker w :=
  specLift_unique 𝔓 P _ ψ x hx hxw

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenAlg =====
section

/-!
# (C2d, algebra part) The generic lift reduces to `w` and is functorial in the chart

`genLift_reduce`: whenever the generic lift of `w` sends `z` into `B = integralClosure A Ω`, the
reduction mod `𝔓` is `w z` (transported by `quotEquiv`).
`genLift_comp`: for an `A`-algebra map `φ : P₁.Ring → P₃.Ring` of standard etale algebras,
`genLift (w₃ ∘ φ) = genLift w₃ ∘ φ`.
-/

set_option autoImplicit false

universe u

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
variable (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]
variable {κ : Type u} [Field κ] [Algebra A κ]

/-- (C2d-i) The generic lift reduces to `w` mod `𝔓` wherever it is integral. -/
theorem genLift_reduce [IsSepClosed Ω] [IsAlgClosed κ] (P : StandardEtalePair A)
    (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (w : P.Ring →ₐ[A] κ) (z : P.Ring) (y : integralClosure A Ω)
    (hy : (y : Ω) = genLift 𝔓 P hκ hker w z) :
    Ideal.Quotient.mk 𝔓 y = quotEquiv 𝔓 hκ hker (w z) := by
  obtain ⟨p, n, hp⟩ := (selfPres P).exists_mul_aeval_x_g_pow_eq_aeval_x z
  have hp' : z * aeval P.X P.g ^ n = aeval P.X p := hp
  obtain ⟨x, hx, hxw⟩ := genLift_X 𝔓 P hκ hker w
  let Φ : P.Ring →ₐ[A] integralClosure A Ω ⧸ 𝔓 := (quotEquiv 𝔓 hκ hker).toAlgHom.comp w
  let M : integralClosure A Ω →ₐ[A] integralClosure A Ω ⧸ 𝔓 := Ideal.Quotient.mkₐ A 𝔓
  have hMx : M x = Φ P.X := hxw
  have key : ∀ q : A[X], M (aeval x q) = Φ (aeval P.X q) := fun q => by
    rw [← Polynomial.aeval_algHom_apply M, ← Polynomial.aeval_algHom_apply Φ, hMx]
  have hcoe : ∀ q : A[X], ((aeval x q : integralClosure A Ω) : Ω) =
      genLift 𝔓 P hκ hker w (aeval P.X q) := fun q => by
    rw [coe_aeval, hx, Polynomial.aeval_algHom_apply]
  have hB : y * aeval x P.g ^ n = aeval x p := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hy, hcoe, hcoe, ← map_pow, ← map_mul, hp']
  have hu : IsUnit (Φ (aeval P.X P.g)) :=
    (IsUnit.of_mul_eq_one _ P.aeval_X_g_mul_mk_X).map Φ
  have h2 : M y * Φ (aeval P.X P.g) ^ n = Φ z * Φ (aeval P.X P.g) ^ n :=
    calc M y * Φ (aeval P.X P.g) ^ n = M (y * aeval x P.g ^ n) := by
          rw [map_mul, map_pow, key]
      _ = Φ (z * aeval P.X P.g ^ n) := by rw [hB, key, hp']
      _ = Φ z * Φ (aeval P.X P.g) ^ n := by rw [map_mul, map_pow]
  exact (hu.pow n).mul_left_inj.mp h2

/-- (C2d-ii) The generic lift is functorial in the standard chart. -/
theorem genLift_comp [IsSepClosed Ω] [IsAlgClosed κ] (P₁ P₃ : StandardEtalePair A)
    (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (φ : P₁.Ring →ₐ[A] P₃.Ring) (w₃ : P₃.Ring →ₐ[A] κ) :
    (genLift 𝔓 P₃ hκ hker w₃).comp φ = genLift 𝔓 P₁ hκ hker (w₃.comp φ) := by
  have hint : IsIntegral A (genLift 𝔓 P₃ hκ hker w₃ (φ P₁.X)) :=
    isIntegral_of_root P₁.monic_f (P₁.hasMap_X.map ((genLift 𝔓 P₃ hκ hker w₃).comp φ)).1
  exact genLift_unique 𝔓 P₁ hκ hker _ _ ⟨_, mem_ic hint⟩ rfl
    (genLift_reduce 𝔓 P₃ hκ hker w₃ (φ P₁.X) ⟨_, mem_ic hint⟩ rfl)

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenSp =====
section

/-!
# (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points

`R` a ring, `t` a point of `Spec R` with `Om t` algebraically closed and `chi t : R → Om t` surjective (a closed
point over `k = k̄`), `Ω` a separably closed `R`-field, `𝔓` a prime of the integral closure of `R` in `Ω` over
`ker (chi t)`.

* `ResPt.psi_map`: `psi` is natural in the etale neighbourhood;
* `chartHom k`: the `R`-algebra map of a morphism `k : specE P₄ ⟶ specE P` of standard charts (`map_chartHom`);
* `gl t 𝔓 hκ hker P a'`: the generic lift `P.Ring →ₐ[R] Ω` of a fibre point `a'` of `specE R P.Ring`;
* `gl_map`: `gl` is natural along maps of standard charts; `gl_indep`: the induced `Spec Ω ⟶ W` does not depend
  on the standard chart;
* `genL W a : Spec Ω ⟶ W.left` (any chart computes it: `genL_eq`), natural in `W` (`genL_map`);
* for a geometric point `s` with `s.pt = Spec (algebraMap R s.Ω)` (`genL_w`): `spNat` the natural transformation
  `(geomPtAt t).point.fiber ⟶ s.point.fiber` and `spHom : s.point ⟶ (geomPtAt t).point`, the morphism of points
  whose `sheafFiber` is the specialization map `F_t̄ → F_s` (`spNat_left`: the lift of `a` is `genL W a`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

end Chart

section Lift

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))

/-- The generic lift `P.Ring →ₐ[R] Ω` of a fibre point of a standard chart. -/
def gl (P : StandardEtalePair R) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) : P.Ring →ₐ[R] Ω :=
  letI := (chi t).hom.toAlgebra
  genLift 𝔓 P hκ hker (psiS t P a')

/-- (C2d-iv) The generic lift `Spec Ω ⟶ W` of a fibre point `a` of `geomPtAt t` over `W`. -/
def genL (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    Spec (CommRingCat.of Ω) ⟶ W.left :=
  Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker (exists_std t W a).choose
    (exists_std t W a).choose_spec.choose_spec.choose).toRingHom) ≫ (exists_std t W a).choose_spec.choose.left

end Lift

section Sp

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

end

-- ===== S4.Def_RP_Lefschetz_UnrIn =====
section

/-!
# S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field

`UnrIn A K Ω L`: `L` is a finite Galois subextension of `Ω/K` whose inertia groups on the integral closure of `A`
vanish. For `Ω = K̄` (`AlgebraicClosure K`) this is `unramSet A K` (`unramSet_eq_unrIn`, by `rfl`). The predicate is
transported along any `K`-isomorphism `ι : Ω₁ ≃ₐ[K] Ω₂` (`unrIn_map_iff`), and membership in `K_U` is membership
in one unramified `L` (`mem_maxUnram_iff`), so `y ∈ K_U ↔ ∃ L, UnrIn A K Ω₂ L ∧ ι y ∈ L` (`mem_maxUnram_iff_of_equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism and a group isomorphism -/

section InertiaTransport2

end InertiaTransport2

/-! ### `UnrIn` and its transport -/

section UnrIn

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂] [Algebra A Ω₁]
  [Algebra A Ω₂] [IsScalarTower A K Ω₁] [IsScalarTower A K Ω₂]

theorem intClMap_smul {L₁ : IntermediateField K Ω₁} {L₂ : IntermediateField K Ω₂} (e : L₁ ≃ₐ[K] L₂)
    (σ : L₁ ≃ₐ[K] L₁) (y : integralClosure A L₁) :
    intClMap (A := A) e (σ • y) = AlgEquiv.autCongr e σ • intClMap (A := A) e y := by
  apply Subtype.ext
  show e (σ (y : L₁)) = (AlgEquiv.autCongr e σ) (e (y : L₁))
  simp [AlgEquiv.autCongr_apply]

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

end MemMax

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_GalTr =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime

`A` an integrally closed domain with fraction field `K`, `Ω/K` Galois (e.g. `Ω = K^sep`, infinite). With the Krull
topology on `Gal(Ω/K)` (profinite) and the restriction action on `B = integralClosure A Ω` (discrete), `A = B^G`, so
Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite` applies:
* **`exists_galB_conj`**: two primes `P`, `Q` of `B` over the same prime of `A` are conjugate by an
  `A`-automorphism `σ` of `Ω`: `b ∈ P ↔ galB σ b ∈ Q` (EtCompact SpecLift's `galB`).
Used to compare the specialization morphisms `spHom t s 𝔓` for different primes `𝔓` over a closed point `t`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open RamanujanPetersson.EtCompact.SpecLift IntermediateField

noncomputable section

section GalTr

variable (A K Ω : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

include K in
/-- **Transitivity**: primes `P`, `Q` of `integralClosure A Ω` over the same prime of `A` are conjugate by an
`A`-automorphism of `Ω`. -/
theorem exists_galB_conj (P Q : Ideal (integralClosure A Ω)) [P.IsPrime] [Q.IsPrime]
    (h : P.comap (algebraMap A (integralClosure A Ω)) = Q.comap (algebraMap A (integralClosure A Ω))) :
    ∃ σ : Ω ≃ₐ[A] Ω, ∀ b, b ∈ P ↔ galB σ b ∈ Q := by
  letI := galAct A K Ω
  letI : TopologicalSpace (integralClosure A Ω) := ⊥
  haveI : DiscreteTopology (integralClosure A Ω) := ⟨rfl⟩
  haveI := galAct_smulComm A K Ω
  haveI := galAct_invariant A K Ω
  haveI := galAct_continuous A K Ω
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := Gal(Ω/K)) P Q h
  refine ⟨g.restrictScalars A, fun b => ?_⟩
  have hb : galB (g.restrictScalars A) b = g • b := Subtype.ext (by rw [galB_coe, galAct_coe]; rfl)
  rw [hb, hg, Ideal.smul_mem_pointwise_smul_iff]

end GalTr

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_GalConj =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side

* `adAut t u ht : Aut_R(E) ≃* Aut_R(E)`, `g ↦ t g t⁻¹`, for a ring automorphism `t` of `E` that is semilinear over a
  ring automorphism `u` of `R` (`t ∘ algebraMap = algebraMap ∘ u`).
* For `s : K_U ≃+* K_U` semilinear over `τK : K ≃+* K` (e.g. `σ̃ = sigT φ`, which extends `Frob_K^m ⊗ id`):
  `adPi = adAut s τK` on `π₁(Spec A)`; **`sLift`**: an extension of `s` to `Ω = κ(η)^sep` along `genEmb`
  (`sLift_genEmb`), semilinear over `tauG = fracIso ∘ τK ∘ fracIso⁻¹` (`sLift_algebraMap`);
  `adGal = adAut sLift tauG` on `Gal(η)`, and **`genToPi1_adGal`**: `genToPi1 (adGal g) = adPi (genToPi1 g)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open EtSheaves EtSheaves.GenBr

noncomputable section

section AdAut

end AdAut

section Gen

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))

/-- `s̃` as an algebra isomorphism `(Ω, genEmb) ≃ (Ω, genEmb ∘ s)` over `K_U`. -/
def sLiftAlg : @AlgEquiv (maxUnram A K) (SeparableClosure (genField A)) (SeparableClosure (genField A)) _ _ _
    (algE A K) (algS A K s) :=
  @IsSepClosure.equiv (maxUnram A K) _ (SeparableClosure (genField A)) (SeparableClosure (genField A)) _ _
    (algS A K s)
    (isSepClosure_of A K ((genEmb A K).comp s.toRingHom) (τK.trans (fracIso A K))
      (genEmb_s_algebraMap A K s τK hs))
    (algE A K)
    (isSepClosure_of A K (genEmb A K) (fracIso A K) (genEmb_algebraMap A K))

/-- **`s̃`**: an extension of `s` to `Ω = κ(η)^sep` along `genEmb`. -/
def sLift : SeparableClosure (genField A) ≃+* SeparableClosure (genField A) :=
  @AlgEquiv.toRingEquiv (maxUnram A K) (SeparableClosure (genField A)) (SeparableClosure (genField A)) _ _ _
    (algE A K) (algS A K s) (sLiftAlg A K s τK hs)

/-- **`s̃` extends `s`**. -/
theorem sLift_genEmb (x : maxUnram A K) : sLift A K s τK hs (genEmb A K x) = genEmb A K (s x) :=
  @AlgEquiv.commutes (maxUnram A K) (SeparableClosure (genField A)) (SeparableClosure (genField A)) _ _ _
    (algE A K) (algS A K s) (sLiftAlg A K s τK hs) x

theorem sLift_symm_genEmb (x : maxUnram A K) :
    (sLift A K s τK hs).symm (genEmb A K x) = genEmb A K (s.symm x) := by
  rw [RingEquiv.symm_apply_eq, sLift_genEmb, RingEquiv.apply_symm_apply]

/-- `s̃` is semilinear over `tauG`. -/
theorem sLift_algebraMap (y : genField A) :
    sLift A K s τK hs (algebraMap (genField A) (SeparableClosure (genField A)) y) =
      algebraMap (genField A) (SeparableClosure (genField A)) (tauG A K τK y) := by
  obtain ⟨c, rfl⟩ := (fracIso A K).surjective y
  rw [← genEmb_algebraMap, sLift_genEmb, hs, genEmb_algebraMap]
  show _ = algebraMap (genField A) _ (fracIso A K (τK ((fracIso A K).symm (fracIso A K c))))
  rw [RingEquiv.symm_apply_apply]

end Gen

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_FibSig =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`

`A` a domain with fraction field `K`, `τA : A ≃+* A`, `σ = specAut τA` on `Spec A`, `τK` the extension of `τA` to
`K` (`hτ`), `s : K_U ≃+* K_U` semilinear over `τK` (e.g. `σ̃ = sigT φ` of PI1-SIGMA (i)), `s̃ = sLift` its extension
to `Ω = κ(η)^sep`. Then `Spec s̃` is an isomorphism of geometric points `η̄ ≅ σ ∘ η̄` (`sigSp_comp`), and
* **`eG G : (σ^*G)_η̄ ≅ G_η̄`** (`pullStalkIso` then `stalkMor` along `Spec s̃⁻¹`), natural in `G` (`eG_natural`);
* **`galRep_eG`**: `eG (g · v) = (s̃⁻¹ g s̃) · eG v` for `g ∈ Gal(η)`;
* **`fibRep_eG`** (PI1-SIGMA (ii)): `eG (fibRep (σ^*G) h v) = fibRep G (s⁻¹ h s) (eG v)` for `h ∈ π₁(Spec A)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Pt

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

variable (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))

include hτ in
theorem sLift_iotaG (a : A) : sLift A K s τK hs (iotaG A a) = iotaG A (τA a) := by
  rw [iotaG_eq A K, iotaG_eq A K, sLift_genEmb, hs, hτ]

/-- `Spec s̃`. -/
def sigSp : Spec (CommRingCat.of (SeparableClosure (genField A))) ⟶
    Spec (CommRingCat.of (SeparableClosure (genField A))) :=
  Spec.map (CommRingCat.ofHom (sLift A K s τK hs : SeparableClosure (genField A) →+* SeparableClosure (genField A)))

end Pt

section Fib

end Fib

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_GenTw =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist

`σ := Spec τ` for a ring automorphism `τ` of `R`. For a chart `g : specE P ⟶ W` of `(W, a)` at `t₁`:
* `twChart τ P g : specE (twP τ P) ⟶ σ^* W` (the coefficient-twisted chart);
* `twPt`: the matching fibre point of `specE (twP τ P)` at `t₂` (through `θ : Ω_{t₁} →+* Ω_{t₂}`);
* **`genL_tw`**: `Spec τ̃ ≫ genL_{t₂,𝔓₂}(σ^* W, b) ≫ pr₁ = genL_{t₁,𝔓₁}(W, a)` for the fibre point `b` of `σ^* W`
  over `θ ≫ a`, when `τ̃ : Ω₂ ≃+* Ω₁` is `τ`-semilinear and `𝔓₂ = τ̃⁻¹ 𝔓₁`.
So the `σ`-transport of a specialization morphism at `t₂` is a specialization morphism at `t₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtPBC

universe u

variable {R : Type u} [CommRing R] (τ : R ≃+* R)

variable (t₁ t₂ : Spec (CommRingCat.of R)) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τ r))

include hθ in
theorem twPsi_w (P : StandardEtalePair R) (a' : (geomPtAt t₁).point.fiber.obj (specE R P.Ring)) :
    Spec.map (CommRingCat.ofHom (twPsi τ t₁ t₂ θ P a')) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (twP τ P).Ring)) = (geomPtAt t₂).pt := by
  let _ : Algebra R (Om t₁) := (chi t₁).hom.toAlgebra
  rw [← Spec.map_comp]
  refine Eq.trans ?_ (Spec.map_preimage (geomPtAt t₂).pt)
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  change θ (psiS t₁ P a' ((twE τ P).symm (algebraMap R _ r))) = (chi t₂).hom r
  have h1 : (twE τ P).symm (algebraMap R (twP τ P).Ring r) = algebraMap R P.Ring (τ.symm r) := by
    rw [RingEquiv.symm_apply_eq, twE_algebraMap, RingEquiv.apply_symm_apply]
  rw [h1, AlgHom.commutes]
  exact (hθ (τ.symm r)).trans (congrArg (chi t₂).hom (τ.apply_symm_apply r))

/-- **The twisted fibre point** of `specE (twP τ P)` at `t₂`. -/
def twPt (P : StandardEtalePair R) (a' : (geomPtAt t₁).point.fiber.obj (specE R P.Ring)) :
    (geomPtAt t₂).point.fiber.obj (specE R (twP τ P).Ring) :=
  (Over.homMk (Spec.map (CommRingCat.ofHom (twPsi τ t₁ t₂ θ P a'))) (twPsi_w τ t₁ t₂ θ hθ P a') :
    CategoryTheory.Over.mk (geomPtAt t₂).pt ⟶ (Scheme.Etale.forget _).obj (specE R (twP τ P).Ring))

theorem psiS_twPt (P : StandardEtalePair R) (a' : (geomPtAt t₁).point.fiber.obj (specE R P.Ring)) (c : P.Ring) :
    psiS t₂ (twP τ P) (twPt τ t₁ t₂ θ hθ P a') (twE τ P c) = θ (psiS t₁ P a' c) := by
  rw [psiS_of_left t₂ (twP τ P) _ (twPsi τ t₁ t₂ θ P a') rfl]
  change θ (psiS t₁ P a' ((twE τ P).symm (twE τ P c))) = _
  rw [RingEquiv.symm_apply_apply]

theorem twPt_left (P : StandardEtalePair R) (a' : (geomPtAt t₁).point.fiber.obj (specE R P.Ring)) :
    ((geomPtAt t₂).liftOf (twPt τ t₁ t₂ θ hθ P a')).left ≫
        Spec.map (CommRingCat.ofHom (twE τ P : P.Ring →+* (twP τ P).Ring)) =
      Spec.map (CommRingCat.ofHom θ) ≫ ((geomPtAt t₁).liftOf a').left := by
  let _ : Algebra R (Om t₁) := (chi t₁).hom.toAlgebra
  have ha : ((geomPtAt t₁).liftOf a').left = Spec.map (CommRingCat.ofHom (psiS t₁ P a').toRingHom) :=
    ((Spec.map_preimage _).trans (Category.comp_id _)).symm
  have key : Spec.map (CommRingCat.ofHom (twPsi τ t₁ t₂ θ P a')) ≫
      Spec.map (CommRingCat.ofHom (twE τ P : P.Ring →+* (twP τ P).Ring)) =
      Spec.map (CommRingCat.ofHom θ) ≫ Spec.map (CommRingCat.ofHom (psiS t₁ P a').toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    change θ (psiS t₁ P a' ((twE τ P).symm (twE τ P c))) = θ (psiS t₁ P a' c)
    rw [RingEquiv.symm_apply_apply]
  exact key.trans (congrArg (Spec.map (CommRingCat.ofHom θ) ≫ ·) ha.symm)

section Main

end Main

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_B1_SpConj =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2a: specialization morphisms for conjugate primes

EtCompact's specialization morphism `spHom t s 𝔓 : s ⟶ t̄` depends on a prime `𝔓` of `integralClosure R Ω` over
the closed point `t`. For an `R`-automorphism `σ` of `Ω` carrying `𝔓` to `𝔓'` (`b ∈ 𝔓 ↔ galB σ b ∈ 𝔓'`):
* `genLift_conj`, `gl_conj`, `genL_conj`: `σ ∘ (generic lift at 𝔓) = (generic lift at 𝔓')`;
* **`autHom_spHom_conj`**: `autHom (Spec σ) ≫ spHom 𝔓 = spHom 𝔓'` (generalizes SpGerm's `autHom_spHom`);
* **`sheafFiber_spHom_conj`**: on stalks, `sp_𝔓' = σ · sp_𝔓` (`stalkAut` of `Spec σ` after `sp_𝔓`).
With GalTr's `exists_galB_conj`, any two specialization maps `F_t̄ → F_s` differ by a Galois element.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt

section GenLift

variable {A : Type u} {Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]
  (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime] {κ : Type u} [Field κ] [Algebra A κ] (P : StandardEtalePair A)

/-- `σ ∘ genLift 𝔓 = genLift 𝔓'` when `σ` carries `𝔓` to `𝔓'`. -/
theorem genLift_conj [IsSepClosed Ω] [IsAlgClosed κ] (hκ : Function.Surjective (algebraMap A κ))
    (hker : RingHom.ker (algebraMap A κ) = 𝔓.comap (algebraMap A (integralClosure A Ω)))
    (𝔓' : Ideal (integralClosure A Ω)) [𝔓'.IsPrime]
    (hker' : RingHom.ker (algebraMap A κ) = 𝔓'.comap (algebraMap A (integralClosure A Ω)))
    (σ : Ω ≃ₐ[A] Ω) (hσ : ∀ b, b ∈ 𝔓 ↔ galB σ b ∈ 𝔓') (w : P.Ring →ₐ[A] κ) :
    (σ : Ω →ₐ[A] Ω).comp (genLift 𝔓 P hκ hker w) = genLift 𝔓' P hκ hker' w := by
  obtain ⟨x, hx, hxw⟩ := genLift_X 𝔓 P hκ hker w
  refine genLift_unique 𝔓' P hκ hker' w _ (galB σ x) (by rw [galB_coe, hx]; rfl) ?_
  obtain ⟨a, ha⟩ := hκ (w P.X)
  have h1 : Ideal.Quotient.mk 𝔓 x = Ideal.Quotient.mk 𝔓 (algebraMap A (integralClosure A Ω) a) := by
    rw [hxw, ← ha, AlgEquiv.commutes, Ideal.Quotient.mk_algebraMap]
  have h2 : x - algebraMap A (integralClosure A Ω) a ∈ 𝔓 := Ideal.Quotient.eq.1 h1
  have h3 : galB σ x - algebraMap A (integralClosure A Ω) a ∈ 𝔓' := by
    have := (hσ _).1 h2
    rwa [map_sub, AlgHom.commutes] at this
  rw [Ideal.Quotient.eq.2 h3, ← ha, AlgEquiv.commutes, Ideal.Quotient.mk_algebraMap]

end GenLift

section Lift

end Lift

section Sp

end Sp

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_B1_KLink =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`

For a `k`-point `x₀ : Spec k ⟶ Spec A` and `x₁ = movePt x₀` (so `x₁ ≫ σ = Spec τk ≫ x₀`), with separable residue
embeddings, the identifications `kPtStalkIso` carry EtArith-P's `stkT` to SpTwB's `stkTg` for the semilinear
`thK : Ω_{t₀} → Ω_{t₁}` read off from `Spec τk` (`kLink`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  (τk : k ≃+* k) (τA : A ≃+* A) (x₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
  (h₀ : PtSep x₀) (h₁ : PtSep (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))

/-- **The fibre identity behind `kLink`.** -/
theorem kLink_fib (W : (Spec (CommRingCat.of A)).Etale) (a : (geomPtAt (ptCtr x₀)).point.fiber.obj W) :
    (kPtIso (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.hom.app ((etPull (EtArithA.specAut τA).hom).obj W)
      ((fiberMapIso (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).hom.app W
        ((EtPBC.C1.ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
          (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm).hom.app W
            ((kPtIso x₀ h₀).hom.hom.app W a))) =
    (fiberMapIso (EtArithA.specAut τA).hom (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)))).hom.app W
      ((EtPBC.C1.ptMor (geomPtAt (ptCtr x₀)) ((geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).map (EtArithA.specAut τA).hom)
        (Spec.map (CommRingCat.ofHom (thK k A τk τA x₀ h₀ h₁)))
        (thS_w A τA _ _ (thK k A τk τA x₀ h₀ h₁) (thK_chi k A τk τA x₀ h₀ h₁))).hom.app W a) := by
  apply fiber_ext
  apply pullback.hom_ext
  · have lhs := (Category.assoc _ _ _).trans (congrArg ((EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.left ≫ ·)
      ((EtArithP.liftOf_fMI_hom_fst (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) W _).trans
        ((EtArithP.liftOf_ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
          (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm W _).trans
          (congrArg ((mvSq τk (EtArithA.specAut τA) x₀).σ ≫ ·) (kPtIso_hom_left k A x₀ h₀ W a)))))
    have rhs := (EtArithP.liftOf_fMI_hom_fst (EtArithA.specAut τA).hom (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))) W _).trans
      ((EtArithP.liftOf_ptMor (geomPtAt (ptCtr x₀)) ((geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).map (EtArithA.specAut τA).hom)
        (Spec.map (CommRingCat.ofHom (thK k A τk τA x₀ h₀ h₁)))
        (thS_w A τA _ _ (thK k A τk τA x₀ h₀ h₁) (thK_chi k A τk τA x₀ h₀ h₁)) W a).trans
        (congrArg (· ≫ ((geomPtAt (ptCtr x₀)).liftOf a).left) (specMap_thK k A τk τA x₀ h₀ h₁)))
    have hfK : fK k A τk τA x₀ h₀ h₁ ≫ ((geomPtAt (ptCtr x₀)).liftOf a).left =
        (EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.left ≫ Spec.map (CommRingCat.ofHom (τk : k →+* k)) ≫ (EK k A x₀ h₀).hom.left ≫
          ((geomPtAt (ptCtr x₀)).liftOf a).left :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
    exact lhs.trans (hfK.symm.trans rhs.symm)
  · exact (Over.w _).trans (Over.w _).symm

variable (Λ : Type) [CommRing Λ]

/-- **EtArith-P's `stkT` is `stkTg` under `kPtStalkIso`.** -/
theorem kLink (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)
    (y : stalk Λ G (ptCtr x₀)) :
    ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x₀).hom
      (((kPtStalkIso Λ x₀ h₀).hom.app G).hom y)) =
    (stkTg A τA (ptCtr x₀) (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) (thK k A τk τA x₀ h₀ h₁) (thK_chi k A τk τA x₀ h₀ h₁) Λ G φG).hom y := by
  obtain ⟨j, z, rfl⟩ := EtPBC.C1.exists_germ (geomPtAt (ptCtr x₀)) G.obj y
  have g1 := EtSpecial.sheafFiber_germ (kPtIso x₀ h₀).hom G j.1 j.2 z
  have g2 := EtPBC.C1.stalkMor_germ (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
    (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm Λ G j.1
    ((kPtIso x₀ h₀).hom.hom.app j.1 j.2) z
  have g3 := EtArithP.pullStalkIso_inv_germ (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) G j.1
    ((EtPBC.C1.ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
      (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm).hom.app j.1
        ((kPtIso x₀ h₀).hom.hom.app j.1 j.2)) z
  have g4 := EtArithP.stalkF_map_germ (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) φG.hom ((etPull (EtArithA.specAut τA).hom).obj j.1)
    ((fiberMapIso (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).hom.app j.1
      ((EtPBC.C1.ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
        (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm).hom.app j.1
          ((kPtIso x₀ h₀).hom.hom.app j.1 j.2)))
    (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z)
  have g5 := EtSpecial.sheafFiber_germ (kPtIso (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv G ((etPull (EtArithA.specAut τA).hom).obj j.1)
    ((fiberMapIso (EtArithA.specAut τA).hom (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).hom.app j.1
      ((EtPBC.C1.ptMor (EtArithA.kPt x₀) ((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).map (EtArithA.specAut τA).hom)
        (mvSq τk (EtArithA.specAut τA) x₀).σ (mvSq τk (EtArithA.specAut τA) x₀).wσ.symm).hom.app j.1
          ((kPtIso x₀ h₀).hom.hom.app j.1 j.2)))
    ((φG.hom.hom.app (op ((etPull (EtArithA.specAut τA).hom).obj j.1))).hom (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z))
  refine (congrArg (fun v => ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom
    ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x₀).hom v)) g1).trans ?_
  refine (congrArg (fun v => ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom
    ((((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).stalkF Λ).map φG.hom).hom
      (((pullStalkIso (EtArithA.specAut τA).hom Λ (EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).inv.app G).hom v))) g2).trans ?_
  refine (congrArg (fun v => ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom
    ((((EtArithA.kPt (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)).stalkF Λ).map φG.hom).hom v)) g3).trans ?_
  refine (congrArg (fun v => ((kPtStalkIso Λ (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.app G).hom v) g4).trans ?_
  refine g5.trans (Eq.trans ?_ (stkTg_germ A τA _ _ _ (thK_chi k A τk τA x₀ h₀ h₁) Λ G φG j.1 j.2 z).symm)
  exact congrArg (fun p => ((geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj j.1)
    p G.obj).hom ((φG.hom.hom.app (op ((etPull (EtArithA.specAut τA).hom).obj j.1))).hom
      (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z))) (kLink_fib k A τk τA x₀ h₀ h₁ j.1 j.2)

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtF =====
section

/-!
# S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`

For `K` an `𝔽_q`-algebra and `φ ∈ π₁(A)` a Frobenius lift (`IsFrobLift A K q φ`, `q = #𝔽_q`):
* `SM M = {y ∈ K_U | y^(q^M) = y}` (`mem_SM`, finite: `finite_SM`); every `σ ∈ π₁` acts on it as a power of
  Frobenius (`exists_pow_on_SM`, from Mathlib's `bijective_frobeniusAlgHom_pow`);
* `frobLift_pow_apply`: `φ^j y = y^(q^j)` on constants;
* **`dense_geo_frob`**: `closure (π₁^geo ⊔ ⟨φ⟩) = π₁` (infinite Galois correspondence);
* `OM M = Fix(K(SM M))`: open (`isOpen_OM`), contains `π₁^geo` (`geo_le_OM`), and **`deg_dvd`**:
  `φ^n ∈ OM M → M ∣ n` (a primitive `(q^M - 1)`-th root of unity in `K_U`, `Kummer.exists_zeta`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB1.ExtF

open RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer Polynomial

section Gen

end Gen

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (Fq : Type) [Field Fq] [Fintype Fq]
  [Algebra Fq K]

/-- Every `σ ∈ π₁` acts on `SM M` as a power of the `q`-Frobenius. -/
theorem exists_pow_on_SM {M : ℕ} (hM : 0 < M) (σ : Pi1 A K) :
    ∃ j : ℕ, ∀ y ∈ SM A K Fq M, σ y = y ^ Fintype.card Fq ^ j := by
  have := finite_SM A K Fq hM
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgHom_pow Fq (SM A K Fq M)).2 (resSM A K Fq M σ)
  refine ⟨j.1, fun y hy => ?_⟩
  have h := congrArg (fun f : SM A K Fq M →ₐ[Fq] SM A K Fq M => ((f ⟨y, hy⟩ : SM A K Fq M) : maxUnram A K)) hj
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, IntermediateField.coe_pow] at h
  exact h.symm

/-- **Density**: `closure (π₁^geo ⊔ ⟨φ⟩) = π₁` for a Frobenius lift `φ`. -/
theorem dense_geo_frob {φ : Pi1 A K} (hφ : IsFrobLift A K (Fintype.card Fq) φ) :
    (pi1geo A K (Fintype.card Fq) ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤ := by
  set C : ClosedSubgroup (Pi1 A K) :=
    ⟨(pi1geo A K (Fintype.card Fq) ⊔ Subgroup.zpowers φ).topologicalClosure,
      Subgroup.isClosed_topologicalClosure _⟩ with hC
  have hfix : IntermediateField.fixedField C.toSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hgeo : x ∈ constFieldU A K (Fintype.card Fq) := by
      have hmem : x ∈ IntermediateField.fixedField (constFieldU A K (Fintype.card Fq)).fixingSubgroup := by
        rw [IntermediateField.mem_fixedField_iff]
        intro σ hσ
        rw [fixingSubgroup_constFieldU] at hσ
        exact hx σ (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left hσ))
      rwa [InfiniteGalois.fixedField_fixingSubgroup] at hmem
    have hCφ : φ ∈ C.toSubgroup :=
      Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers φ))
    obtain ⟨T, hT, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hgeo
    have hc : ∀ y ∈ T, IsConst (Fintype.card Fq) y := fun y hy => hT hy
    choose! n hn hpow using hc
    have hM : 0 < ∏ y ∈ T, n y := Finset.prod_pos fun y hy => hn y hy
    have hTM : (T : Set (maxUnram A K)) ⊆ SM A K Fq (∏ y ∈ T, n y) := fun y hy => by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hy
      rw [SetLike.mem_coe, mem_SM, hk]
      exact pow_pow_mul_eq (hpow y hy) k
    have hxM : x ∈ IntermediateField.adjoin K (SM A K Fq (∏ y ∈ T, n y) : Set (maxUnram A K)) :=
      IntermediateField.adjoin.mono K _ _ hTM hxT
    have hall : ∀ σ : Pi1 A K, σ x = x := by
      intro σ
      obtain ⟨j, hj⟩ := exists_pow_on_SM A K Fq hM σ
      have hle : IntermediateField.adjoin K (SM A K Fq (∏ y ∈ T, n y) : Set (maxUnram A K)) ≤
          eqField A K σ (φ ^ j) := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        show σ y = (φ ^ j) y
        rw [hj y hy, frobLift_pow_apply hφ j y ⟨_, hM, (mem_SM A K Fq _ y).1 hy⟩]
      have h1 : σ x = (φ ^ j) x := hle hxM
      rw [h1]
      exact hx _ (C.toSubgroup.pow_mem hCφ j)
    have : x ∈ IntermediateField.fixedField (⊥ : IntermediateField K (maxUnram A K)).fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      exact hall σ
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
  have h := InfiniteGalois.fixingSubgroup_fixedField C
  rw [hfix, IntermediateField.fixingSubgroup_bot] at h
  exact h.symm

end RamanujanPetersson.EtArithB1.ExtF

end


end

-- ===== S4.Def_RP_Lefschetz_PtPro =====
section

/-!
# S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)

* `finite_setOf_pow_eq`, `finite_quot_ker`: points with values in a finite set have finite residue rings.
* `resPt`, `jPt`: restriction `π₁(U) → Gal(L/K)` and the inclusion `O_L → O_{K_U}` (the pro-chart over `A`) for a
  finite unramified Galois level `L`, with `resPt_surjective`, `jPt_smul`.
* `exists_frob_pro`: for a point `w` of the pro-chart with `Fr ∘ w = w` on `A` (finite image), some `F ∈ π₁(U)` has
  `w ∘ F = Fr ∘ w` (finite levels by `hom_smul_trans`, then compactness of `π₁(U)`).
* `IsFrobPt Fr u F` and `exists_isFrobPt`: every point `u` of `A` has a Frobenius element.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtProGen

end PtProGen

section PtPro

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

theorem jPt_smul {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [Normal K L]
    (σ : Pi1 A K) (b : integralClosure A L) : jPt A K hLU (resPt A K hLU σ • b) = σ • jPt A K hLU b := by
  refine Subtype.ext (Subtype.ext ?_)
  show (((resPt A K hLU σ (b : L)) : L) : AlgebraicClosure K) =
    ((σ (IntermediateField.inclusion hLU (b : L)) : maxUnram A K) : AlgebraicClosure K)
  exact resPt_apply A K hLU σ (b : L)

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- `F ∈ π₁(U)` is a (degree-`Fr`) Frobenius element at the point `u` of `A`: some extension `w` of `u` to the
pro-chart has `w ∘ F = Fr ∘ w`. -/
def IsFrobPt {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : A →+* Ω) (F : Pi1 A K) : Prop :=
  ∃ w : proChart A K A →+* Ω, w.comp (algebraMap A (proChart A K A)) = u ∧ ∀ b, w (F • b) = Fr (w b)

end PtPro

end

end Lefschetz
end RamanujanPetersson


end


