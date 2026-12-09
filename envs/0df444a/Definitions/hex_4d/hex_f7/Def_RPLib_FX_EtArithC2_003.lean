-- Prove2me | Definitions.hex_4d.hex_f7.Def_RPLib_FX_EtArithC2_003
-- name    : RPLib_FX_EtArithC2_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T21:15:18.030593+00:00
-- url     : https://prove2.me/theorems/4df75e59-58ff-5480-ad9d-ef40c0b33b4b
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 003
-- statement:
--   File 003 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_EtArith_B1_TwPair`: S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs
--   * `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
--   * `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
--   * `S4.Def_RP_Lefschetz_ZlCone`: S4-Lefschetz, L7c1: the `ℤ_l` tower of a lisse sheaf on a curve satisfies `ConeHyp`
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_8e.hex_63.Def_RPLib_FX_Lisse2D_074

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 003

Declarations of the formalization of the trace formula for a lisse Weil sheaf G of Λ-modules on
U = A^1 minus the zeros of a polynomial over the algebraic closure of a finite field, in fundamental-group
(cone complex) form: the sum over U(F_{q^m}) of the traces of Frobenius on the stalks of G equals the
alternating trace of Frobenius on the compactly supported cochain complex of the monodromy representation
(trace_formula_U), and of the Frobenius-equivariant identification of the stalk of j_* G at a puncture with
the inertia invariants of the generic stalk (kEquivH_arithPt), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Weil sheaf and
closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_*,
RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB2_*, RPLib_FX_EtArithB3_* and RPLib_FX_EtArithC1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_EtArith_B1_TwPair`: S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs
* `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
* `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
* `S4.Def_RP_Lefschetz_ZlCone`: S4-Lefschetz, L7c1: the `ℤ_l` tower of a lisse sheaf on a curve satisfies `ConeHyp`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_PicDescent_E4 =====
section

/-!
# S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`

For a function field `F / Fq` with full constant field `K = constField Fq F` (`#K = q ^ d`, `d = [K : Fq]`,
`card_constField`), `F` is rebased as a function field over `K` with the same separating element `x`:
* instances `Algebra K[X] F` (`x ↦ xF Fq F`), `Algebra (RatFunc K) F`, the towers, `FunctionField K F`,
  `Algebra.IsSeparable (RatFunc K) F`; `xF_constField : xF K F = xF Fq F`;
* `constField_K : constField K F = ⊥` (`F / K` is geometrically connected),
  `exists_deg_one_K` (F. K. Schmidt over `K`), `finite_Pic0_K`;
so parts A–E apply over `K` with `q ^ d` in place of `q`; the `K`-Frobenius is `π ^ d` (`mem_Lc_K`).
Restated over `K`: `picBarEquivK`, `pic0BarEquivK`, `picBaseEquivK`, `pic0BaseEquivK`, `classNumber_barK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Rebase

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

noncomputable instance fintype_constField : Fintype (constField Fq F) :=
  @Fintype.ofFinite _ (Module.finite_of_finite Fq)

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtArith_B1_TwPair =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs

For a ring automorphism `τ` of `R` and a standard étale pair `P` over `R`:
* `twP τ P`: the pair with coefficients mapped by `τ`;
* `twE τ P : P.Ring ≃+* (twP τ P).Ring`, `τ`-semilinear (`twE_algebraMap`), `twE_X`;
* **`genLift_tw`**: the generic lift (EtCompact `genLift`) is transported by a `τ`-semilinear isomorphism of
  separably closed fields `τ̃ : Ω₂ ≃+* Ω₁`, a `τ`-semilinear map of residue fields `θ : κ₁ →+* κ₂` and primes
  `𝔓₂ = τ̃⁻¹ 𝔓₁`: `τ̃ (genLift 𝔓₂ (twP τ P) w₂ (twE c)) = genLift 𝔓₁ P w₁ c` when `w₂ ∘ twE = θ ∘ w₁`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtCompact.SpecLift

universe u

section Pair

variable {R : Type u} [CommRing R] (τ : R ≃+* R)

/-- The coefficient twist of a standard étale pair. -/
def twP (P : StandardEtalePair R) : StandardEtalePair R where
  f := P.f.map (τ : R →+* R)
  monic_f := P.monic_f.map _
  g := P.g.map (τ : R →+* R)
  cond := by
    obtain ⟨p₁, p₂, n, h⟩ := P.cond
    refine ⟨p₁.map (τ : R →+* R), p₂.map (τ : R →+* R), n, ?_⟩
    rw [Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, h,
      Polynomial.map_pow]

/-- The ring automorphism of `R[X][Y]` mapping all coefficients by `τ`. -/
def tw2 : Polynomial (Polynomial R) ≃+* Polynomial (Polynomial R) :=
  Polynomial.mapEquiv (Polynomial.mapEquiv τ)

theorem tw2_C (p : Polynomial R) : tw2 τ (C p) = C (p.map (τ : R →+* R)) := by
  simp [tw2]

theorem tw2_X : tw2 τ (X : Polynomial (Polynomial R)) = X := by
  simp [tw2]

theorem span_tw (P : StandardEtalePair R) :
    Ideal.span {C (twP τ P).f, X * C (twP τ P).g - 1} =
      (Ideal.span {C P.f, X * C P.g - 1}).map ((tw2 τ : Polynomial (Polynomial R) ≃+* _) :
        Polynomial (Polynomial R) →+* Polynomial (Polynomial R)) := by
  rw [Ideal.map_span, Set.image_pair]
  simp only [RingEquiv.coe_toRingHom, map_sub, map_mul, map_one, tw2_C, tw2_X]
  rfl

variable (P : StandardEtalePair R)

/-- **The `τ`-semilinear isomorphism** `P.Ring ≃+* (twP τ P).Ring`. -/
def twE : P.Ring ≃+* (twP τ P).Ring :=
  Ideal.quotientEquiv _ _ (tw2 τ) (span_tw τ P)

theorem twE_mk (p : Polynomial (Polynomial R)) :
    twE τ P (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (tw2 τ p) :=
  rfl

theorem twE_X : twE τ P P.X = (twP τ P).X := by
  change twE τ P (Ideal.Quotient.mk _ (C (X : Polynomial R))) = Ideal.Quotient.mk _ (C (X : Polynomial R))
  rw [twE_mk, tw2_C, Polynomial.map_X]

theorem twE_algebraMap (r : R) : twE τ P (algebraMap R P.Ring r) = algebraMap R (twP τ P).Ring (τ r) := by
  change twE τ P (Ideal.Quotient.mk _ (C (C r))) = Ideal.Quotient.mk _ (C (C (τ r)))
  rw [twE_mk, tw2_C, Polynomial.map_C]
  rfl

end Pair

section Lift

variable {R : Type u} [CommRing R] (τ : R ≃+* R) (P : StandardEtalePair R)
  {Ω₁ Ω₂ : Type*} [Field Ω₁] [Field Ω₂] [Algebra R Ω₁] [Algebra R Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (τt : Ω₂ ≃+* Ω₁) (hτt : ∀ r, τt (algebraMap R Ω₂ (τ r)) = algebraMap R Ω₁ r)

include hτt in
theorem isIntegral_tw {x : Ω₂} (hx : IsIntegral R x) : IsIntegral R (τt x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (τ.symm : R →+* R), hp.map _, ?_⟩
  have h1 : (algebraMap R Ω₁).comp (τ.symm : R →+* R) = (τt : Ω₂ →+* Ω₁).comp (algebraMap R Ω₂) := by
    ext r
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [← hτt (τ.symm r), RingEquiv.apply_symm_apply]
  have h2 := Polynomial.hom_eval₂ p (algebraMap R Ω₂) (τt : Ω₂ →+* Ω₁) x
  rw [hpx, map_zero] at h2
  rw [Polynomial.eval₂_map, h1]
  exact h2.symm

variable (𝔓₁ : Ideal (integralClosure R Ω₁)) [𝔓₁.IsPrime] (𝔓₂ : Ideal (integralClosure R Ω₂)) [𝔓₂.IsPrime]
  {κ₁ κ₂ : Type u} [Field κ₁] [Field κ₂] [Algebra R κ₁] [Algebra R κ₂] [IsAlgClosed κ₁] [IsAlgClosed κ₂]

include hτt in
/-- **Semilinear transport of the generic lift.** -/
theorem genLift_tw (h𝔓 : ∀ (b : integralClosure R Ω₂) (b' : integralClosure R Ω₁), (b' : Ω₁) = τt b →
      (b ∈ 𝔓₂ ↔ b' ∈ 𝔓₁))
    (hκ₁ : Function.Surjective (algebraMap R κ₁))
    (hker₁ : RingHom.ker (algebraMap R κ₁) = 𝔓₁.comap (algebraMap R (integralClosure R Ω₁)))
    (hκ₂ : Function.Surjective (algebraMap R κ₂))
    (hker₂ : RingHom.ker (algebraMap R κ₂) = 𝔓₂.comap (algebraMap R (integralClosure R Ω₂)))
    (θ : κ₁ →+* κ₂) (hθ : ∀ r, θ (algebraMap R κ₁ r) = algebraMap R κ₂ (τ r))
    (w₁ : P.Ring →ₐ[R] κ₁) (w₂ : (twP τ P).Ring →ₐ[R] κ₂) (hw : ∀ c, w₂ (twE τ P c) = θ (w₁ c))
    (c : P.Ring) :
    τt (genLift 𝔓₂ (twP τ P) hκ₂ hker₂ w₂ (twE τ P c)) = genLift 𝔓₁ P hκ₁ hker₁ w₁ c := by
  let ψ : P.Ring →ₐ[R] Ω₁ :=
    { toRingHom := ((τt : Ω₂ →+* Ω₁).comp (genLift 𝔓₂ (twP τ P) hκ₂ hker₂ w₂).toRingHom).comp
        (twE τ P : P.Ring →+* (twP τ P).Ring)
      commutes' := fun r => by
        change τt (genLift 𝔓₂ (twP τ P) hκ₂ hker₂ w₂ (twE τ P (algebraMap R P.Ring r))) = algebraMap R Ω₁ r
        rw [twE_algebraMap, AlgHom.commutes, hτt] }
  have hψ : ∀ c, ψ c = τt (genLift 𝔓₂ (twP τ P) hκ₂ hker₂ w₂ (twE τ P c)) := fun _ => rfl
  obtain ⟨x₂, hx₂, hxw₂⟩ := genLift_X 𝔓₂ (twP τ P) hκ₂ hker₂ w₂
  let x₁ : integralClosure R Ω₁ := ⟨τt x₂, isIntegral_tw τ τt hτt x₂.2⟩
  have hx₁ : (x₁ : Ω₁) = ψ P.X := by
    rw [hψ, twE_X]
    exact congrArg τt hx₂
  obtain ⟨a, ha⟩ := hκ₁ (w₁ P.X)
  have h1 : Ideal.Quotient.mk 𝔓₂ x₂ = Ideal.Quotient.mk 𝔓₂ (algebraMap R (integralClosure R Ω₂) (τ a)) := by
    rw [hxw₂, ← twE_X, hw, ← ha, hθ, AlgEquiv.commutes, Ideal.Quotient.mk_algebraMap]
  have h2 : x₂ - algebraMap R (integralClosure R Ω₂) (τ a) ∈ 𝔓₂ := Ideal.Quotient.eq.1 h1
  have h3 : x₁ - algebraMap R (integralClosure R Ω₁) a ∈ 𝔓₁ := by
    refine (h𝔓 _ _ ?_).1 h2
    have e1 : ((x₁ - algebraMap R (integralClosure R Ω₁) a : integralClosure R Ω₁) : Ω₁) =
        τt x₂ - algebraMap R Ω₁ a := rfl
    have e2 : ((x₂ - algebraMap R (integralClosure R Ω₂) (τ a) : integralClosure R Ω₂) : Ω₂) =
        (x₂ : Ω₂) - algebraMap R Ω₂ (τ a) := rfl
    rw [e1, e2, map_sub, hτt]
  have hxw : Ideal.Quotient.mk 𝔓₁ x₁ = quotEquiv 𝔓₁ hκ₁ hker₁ (w₁ P.X) := by
    rw [Ideal.Quotient.eq.2 h3, ← ha, AlgEquiv.commutes, Ideal.Quotient.mk_algebraMap]
  rw [← hψ]
  exact DFunLike.congr_fun (genLift_unique 𝔓₁ P hκ₁ hker₁ w₁ ψ x₁ hx₁ hxw) c

end Lift

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_B1_PrTw =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism

For `τ : R ≃+* R` and a `τ`-semilinear `τ̃ : Ω₂ ≃+* Ω₁` (`τ̃ (r • 1) = τ⁻¹ r • 1` in the form
`τ̃ (algebraMap (τ r)) = algebraMap r`):
* `twB : integralClosure R Ω₁ →+* integralClosure R Ω₂` (restriction of `τ̃⁻¹`), `twB_algebraMap`;
* `twIdeal 𝔓₂ := 𝔓₂.comap twB` (prime), with `mem_twIdeal_iff` (the hypothesis `h𝔓` of `genL_tw`);
* `ker_tw`: the residue-kernel condition `hker` transports along a `τ`-semilinear `θ : κ₁ →+* κ₂`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB1

universe u

variable {R : Type u} [CommRing R] (τ : R ≃+* R) {Ω₁ Ω₂ : Type*} [Field Ω₁] [Field Ω₂] [Algebra R Ω₁]
  [Algebra R Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (τt : Ω₂ ≃+* Ω₁) (hτt : ∀ r, τt (algebraMap R Ω₂ (τ r)) = algebraMap R Ω₁ r)

include hτt in
theorem symm_tw (r : R) : τt.symm (algebraMap R Ω₁ (τ.symm r)) = algebraMap R Ω₂ r := by
  rw [RingEquiv.symm_apply_eq, ← hτt (τ.symm r), RingEquiv.apply_symm_apply]

/-- The restriction of `τ̃⁻¹` to integral closures. -/
def twB : integralClosure R Ω₁ →+* integralClosure R Ω₂ where
  toFun b := ⟨τt.symm b, isIntegral_tw τ.symm τt.symm (symm_tw τ τt hτt) b.2⟩
  map_one' := Subtype.ext (map_one τt.symm)
  map_mul' x y := Subtype.ext (map_mul τt.symm (x : Ω₁) (y : Ω₁))
  map_zero' := Subtype.ext (map_zero τt.symm)
  map_add' x y := Subtype.ext (map_add τt.symm (x : Ω₁) (y : Ω₁))

theorem twB_coe (b : integralClosure R Ω₁) : (twB τ τt hτt b : Ω₂) = τt.symm b := rfl

theorem twB_algebraMap (r : R) :
    twB τ τt hτt (algebraMap R (integralClosure R Ω₁) r) = algebraMap R (integralClosure R Ω₂) (τ r) :=
  Subtype.ext ((RingEquiv.symm_apply_eq τt).2 (hτt r).symm)

variable (𝔓₂ : Ideal (integralClosure R Ω₂))

/-- **The transported prime** `τ̃ 𝔓₂`. -/
def twIdeal : Ideal (integralClosure R Ω₁) := 𝔓₂.comap (twB τ τt hτt)

instance twIdeal_isPrime [𝔓₂.IsPrime] : (twIdeal τ τt hτt 𝔓₂).IsPrime := by
  unfold twIdeal
  infer_instance

theorem mem_twIdeal_iff (b : integralClosure R Ω₂) (b' : integralClosure R Ω₁) (h : (b' : Ω₁) = τt b) :
    b ∈ 𝔓₂ ↔ b' ∈ twIdeal τ τt hτt 𝔓₂ := by
  have e : twB τ τt hτt b' = b := Subtype.ext (by rw [twB_coe, h, RingEquiv.symm_apply_apply])
  rw [twIdeal, Ideal.mem_comap, e]

/-- **The kernel condition transports.** -/
theorem ker_tw {κ₁ κ₂ : Type*} [Field κ₁] [Field κ₂] (χ₁ : R →+* κ₁) (χ₂ : R →+* κ₂) (θ : κ₁ →+* κ₂)
    (hθ : ∀ r, θ (χ₁ r) = χ₂ (τ r))
    (hker₂ : RingHom.ker χ₂ = 𝔓₂.comap (algebraMap R (integralClosure R Ω₂))) :
    RingHom.ker χ₁ = (twIdeal τ τt hτt 𝔓₂).comap (algebraMap R (integralClosure R Ω₁)) := by
  ext r
  have e : r ∈ RingHom.ker χ₁ ↔ τ r ∈ RingHom.ker χ₂ := by
    rw [RingHom.mem_ker, RingHom.mem_ker, ← hθ, map_eq_zero_iff θ θ.injective]
  rw [e, hker₂]
  simp only [Ideal.mem_comap, twIdeal, twB_algebraMap]

end RamanujanPetersson.EtArithB1

end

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

theorem specMap_twE (P : StandardEtalePair R) :
    Spec.map (CommRingCat.ofHom (twE τ P : P.Ring →+* (twP τ P).Ring)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R P.Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (twP τ P).Ring)) ≫ Spec.map (CommRingCat.ofHom (τ : R →+* R)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r => twE_algebraMap τ P r)

/-- **The coefficient-twisted chart** `specE (twP τ P) ⟶ σ^* W` of a chart `g : specE P ⟶ W`. -/
def twChart (P : StandardEtalePair R) {W : (Spec (CommRingCat.of R)).Etale} (g : specE R P.Ring ⟶ W) :
    specE R (twP τ P).Ring ⟶ (etPull (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).obj W :=
  MorphismProperty.Over.homMk
    (pullback.lift (Spec.map (CommRingCat.ofHom (twE τ P : P.Ring →+* (twP τ P).Ring)) ≫ g.left)
      (Spec.map (CommRingCat.ofHom (algebraMap R (twP τ P).Ring)))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (MorphismProperty.Over.w g)).trans (specMap_twE τ P))))
    (pullback.lift_snd _ _ _)

theorem twChart_fst (P : StandardEtalePair R) {W : (Spec (CommRingCat.of R)).Etale} (g : specE R P.Ring ⟶ W) :
    (twChart τ P g).left ≫ pullback.fst W.hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) =
      Spec.map (CommRingCat.ofHom (twE τ P : P.Ring →+* (twP τ P).Ring)) ≫ g.left :=
  pullback.lift_fst _ _ _

variable (t₁ t₂ : Spec (CommRingCat.of R)) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τ r))

/-- The ring map of the twisted fibre point. -/
def twPsi (P : StandardEtalePair R) (a' : (geomPtAt t₁).point.fiber.obj (specE R P.Ring)) :
    (twP τ P).Ring →+* Om t₂ :=
  letI := (chi t₁).hom.toAlgebra
  θ.comp ((psiS t₁ P a').toRingHom.comp ((twE τ P).symm : (twP τ P).Ring →+* P.Ring))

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

theorem psiS_of_left (t : Spec (CommRingCat.of R)) (P : StandardEtalePair R)
    (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) (φ : P.Ring →+* Om t)
    (h : ((geomPtAt t).liftOf a').left = Spec.map (CommRingCat.ofHom φ)) (c : P.Ring) : psiS t P a' c = φ c := by
  have h' : psi t (V := specE R P.Ring) (B := CommRingCat.of P.Ring) (𝟙 (Spec (CommRingCat.of P.Ring))) a' =
      CommRingCat.ofHom φ := by
    apply Spec.map_injective
    exact (Spec.map_preimage _).trans ((Category.comp_id _).trans h)
  exact congrArg (fun f => f.hom c) h'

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

variable {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂] [Algebra R Ω₁] [Algebra R Ω₂]
  (𝔓₁ : Ideal (integralClosure R Ω₁)) [𝔓₁.IsPrime] (𝔓₂ : Ideal (integralClosure R Ω₂)) [𝔓₂.IsPrime]
  [IsAlgClosed (Om t₁)] [IsAlgClosed (Om t₂)]
  (hκ₁ : Function.Surjective (chi t₁).hom)
  (hker₁ : RingHom.ker (chi t₁).hom = 𝔓₁.comap (algebraMap R (integralClosure R Ω₁)))
  (hκ₂ : Function.Surjective (chi t₂).hom)
  (hker₂ : RingHom.ker (chi t₂).hom = 𝔓₂.comap (algebraMap R (integralClosure R Ω₂)))
  (τt : Ω₂ ≃+* Ω₁) (hτt : ∀ r, τt (algebraMap R Ω₂ (τ r)) = algebraMap R Ω₁ r)
  (h𝔓 : ∀ (b : integralClosure R Ω₂) (b' : integralClosure R Ω₁), (b' : Ω₁) = τt b → (b ∈ 𝔓₂ ↔ b' ∈ 𝔓₁))

include hθ hτt h𝔓 in
theorem gl_tw (P : StandardEtalePair R) (a' : (geomPtAt t₁).point.fiber.obj (specE R P.Ring)) (c : P.Ring) :
    τt (gl t₂ 𝔓₂ hκ₂ hker₂ (twP τ P) (twPt τ t₁ t₂ θ hθ P a') (twE τ P c)) = gl t₁ 𝔓₁ hκ₁ hker₁ P a' c := by
  let _ : Algebra R (Om t₁) := (chi t₁).hom.toAlgebra
  let _ : Algebra R (Om t₂) := (chi t₂).hom.toAlgebra
  exact genLift_tw τ P τt hτt 𝔓₁ 𝔓₂ h𝔓 hκ₁ hker₁ hκ₂ hker₂ θ hθ (psiS t₁ P a')
    (psiS t₂ (twP τ P) (twPt τ t₁ t₂ θ hθ P a')) (psiS_twPt τ t₁ t₂ θ hθ P a') c

include hθ hτt h𝔓 in
/-- **The generic lift under the base twist `σ = Spec τ`**: `Spec τ̃ ≫ genL_{t₂}(σ^* W, b) ≫ pr₁ = genL_{t₁}(W, a)`
for the fibre point `b` of `σ^* W` lying over `θ ≫ a`. -/
theorem genL_tw (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t₁).point.fiber.obj W)
    (b : ((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).point.fiber.obj W)
    (hb : (((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).liftOf b).left =
      Spec.map (CommRingCat.ofHom θ) ≫ ((geomPtAt t₁).liftOf a).left) :
    Spec.map (CommRingCat.ofHom (τt : Ω₂ →+* Ω₁)) ≫
        genL t₂ 𝔓₂ hκ₂ hker₂ ((etPull (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).obj W)
          ((fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app W b) ≫
        pullback.fst W.hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) =
      genL t₁ 𝔓₁ hκ₁ hker₁ W a := by
  obtain ⟨P, g, a', h⟩ := exists_std t₁ W a
  have hag : ((geomPtAt t₁).liftOf a).left = ((geomPtAt t₁).liftOf a').left ≫ g.left := by
    rw [← h]
    rfl
  have h'' : (geomPtAt t₂).point.fiber.map (twChart τ P g) (twPt τ t₁ t₂ θ hθ P a') =
      (fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app W b := by
    apply fiber_ext
    apply pullback.hom_ext
    · have e1 := left_fiberMapIso_inv (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂) W
        ((fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app W b)
      have e3 : (((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).liftOf b).left =
          ((geomPtAt t₂).liftOf ((fiberMapIso (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂)).hom.app
            W b)).left ≫ pullback.fst W.hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) :=
        (congrArg (fun z => (((geomPtAt t₂).map (Spec.map (CommRingCat.ofHom (τ : R →+* R)))).liftOf z).left)
          (fiberMapIso_inv_hom (Spec.map (CommRingCat.ofHom (τ : R →+* R))) (geomPtAt t₂) W b)).symm.trans e1
      refine Eq.trans ?_ e3
      refine Eq.trans ?_ hb.symm
      change (((geomPtAt t₂).liftOf (twPt τ t₁ t₂ θ hθ P a')).left ≫ (twChart τ P g).left) ≫
        pullback.fst W.hom _ = _
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (twChart_fst τ P g)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.left) (twPt_left τ t₁ t₂ θ hθ P a')).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hag.symm)))))
    · exact (Over.w _).trans (Over.w _).symm
  rw [genL_eq t₂ 𝔓₂ hκ₂ hker₂ _ _ (twP τ P) (twChart τ P g) (twPt τ t₁ t₂ θ hθ P a') h'',
    genL_eq t₁ 𝔓₁ hκ₁ hker₁ W a P g a' h]
  have key : Spec.map (CommRingCat.ofHom (τt : Ω₂ →+* Ω₁)) ≫
      Spec.map (CommRingCat.ofHom (gl t₂ 𝔓₂ hκ₂ hker₂ (twP τ P) (twPt τ t₁ t₂ θ hθ P a')).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (twE τ P : P.Ring →+* (twP τ P).Ring)) =
      Spec.map (CommRingCat.ofHom (gl t₁ 𝔓₁ hκ₁ hker₁ P a').toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => gl_tw τ t₁ t₂ θ hθ 𝔓₁ 𝔓₂ hκ₁ hker₁ hκ₂ hker₂ τt hτt h𝔓 P a' c)
  refine (congrArg (Spec.map (CommRingCat.ofHom (τt : Ω₂ →+* Ω₁)) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (twChart_fst τ P g)))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ g.left) key)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Main

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_Lefschetz_ZlCone =====
section

/-!
# S4-Lefschetz, L7c1: the `ℤ_l` tower of a lisse sheaf on a curve satisfies `ConeHyp`

* `zl_good`: the tower `ℤ/l^n` (`CoeffTower.zl`) is good (local, finite, surjective transitions with principal
  kernel `l^n`, `l`-power torsion).
* `exists_quot_level`, `exists_level`: a representation of `π₁(U)` with open kernel factors through the finite
  quotient `π₁ → Gf` cut out by a finite Galois unramified `M ⊆ K_U` (the data consumed by `cone_free` and
  `lefschetz_main`).
* `coneHyp_zl`: for a function field `K/𝔽_q` with full constant field and `l ∤ q`, every `RepTower` over `ℤ_l` on
  `π₁(U)` satisfies `ConeHyp` for `Γ = π₁^geo` and the boundary inertia groups.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue

section ZlGood

end ZlGood

section Level

/-- A representation trivial on the fixer of a finite normal `E` factors through a finite quotient `π` with
`ker π = Fix(E)` (open). -/
theorem exists_quot_level {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L)
    [FiniteDimensional F E] [Normal F E] {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V]
    (ρ : Representation Λ (L ≃ₐ[F] L) V) (hle : E.fixingSubgroup ≤ ρ.ker) :
    ∃ (Gf : Type) (_ : Group Gf) (_ : Fintype Gf) (π : (L ≃ₐ[F] L) →* Gf) (τ : Representation Λ Gf V),
      (∀ σ, π σ = 1 ↔ σ ∈ E.fixingSubgroup) ∧ IsOpen (π.ker : Set (L ≃ₐ[F] L)) ∧ τ.comp π = ρ := by
  have hker : (AlgEquiv.restrictNormalHom (K₁ := L) E).ker = E.fixingSubgroup :=
    IntermediateField.restrictNormalHom_ker E
  have hPρ : (AlgEquiv.restrictNormalHom (K₁ := L) E).ker ≤ ρ.ker := hker ▸ hle
  have : Finite ((L ≃ₐ[F] L) ⧸ (AlgEquiv.restrictNormalHom (K₁ := L) E).ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (AlgEquiv.restrictNormalHom (K₁ := L) E))
  refine ⟨(L ≃ₐ[F] L) ⧸ (AlgEquiv.restrictNormalHom (K₁ := L) E).ker, inferInstance, Fintype.ofFinite _,
    QuotientGroup.mk' _, QuotientGroup.lift _ ρ hPρ, fun σ => ?_, ?_, QuotientGroup.lift_comp_mk' _ ρ hPρ⟩
  · rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hker]
  · rw [QuotientGroup.ker_mk', hker]
    exact E.fixingSubgroup_isOpen

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- **Level data**: a representation of `π₁(U)` with open kernel factors through `π : π₁ → Gf` with
`ker π = Fix(M)` for a finite Galois unramified `M ⊆ K_U`. -/
theorem exists_level {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] (ρ : Representation Λ (Pi1 A K) V)
    (hρ : IsOpen (ρ.ker : Set (Pi1 A K))) :
    ∃ (Mf : IntermediateField K (AlgebraicClosure K)) (_ : Mf ∈ unramSet A K) (hMU : Mf ≤ maxUnram A K)
      (Gf : Type) (_ : Group Gf) (_ : Fintype Gf) (π : Pi1 A K →* Gf) (τ : Representation Λ Gf V),
      (∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup) ∧
      IsOpen (π.ker : Set (Pi1 A K)) ∧ τ.comp π = ρ := by
  classical
  obtain ⟨L, hL, -, hfix⟩ := exists_unramSet_fix A K ρ.ker hρ ∅ (by simp)
  have hMU : L ≤ maxUnram A K := le_maxUnram_of_mem hL
  have : FiniteDimensional K L := hL.1
  have : IsGalois K L := hL.2.1
  have : FiniteDimensional K (IntermediateField.restrict hMU) :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv hMU).toLinearEquiv
  have : Normal K (IntermediateField.restrict hMU) := Normal.of_algEquiv (IntermediateField.restrictAlgEquiv hMU)
  have hle : (IntermediateField.restrict hMU).fixingSubgroup ≤ ρ.ker := by
    intro σ hσ
    apply hfix
    intro y hy
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y ((IntermediateField.mem_restrict hMU y).2 hy)
  obtain ⟨Gf, i1, i2, π, τ, h1, h2, h3⟩ := exists_quot_level (IntermediateField.restrict hMU) ρ hle
  exact ⟨L, hL, hMU, Gf, i1, i2, π, τ, h1, h2, h3⟩

end Level

section ZlCone

end ZlCone

end

end Lefschetz
end RamanujanPetersson


end


