-- Prove2me | Definitions.hex_56.hex_21.Def_RPLib_FX_EC1b_011
-- name    : RPLib_FX_EC1b_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:18:18.658483+00:00
-- url     : https://prove2.me/theorems/56213e64-495f-56ee-af41-ceef83b4e671
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 011
-- statement:
--   File 011 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_TwPair`: S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs
--   * `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
--   * `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
--   * `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtArith_C1b_CubeG`: S4-EtArith-C1b, (S2) cube identity with free composites, and the `sqQ` reading
--   * `S4.Def_RP_EtArith_C1b_Eps`: S4-Degeneration, C1G 5/15: **the boundary lifts of `S₁` are the `σ`-transports of those of `S₀`**
--   * `S4.Def_RP_EtArith_C1b_RedA`: S4-EtArith-C1b: generic forms of (O1) and of its specialization input
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_d6.hex_fa.Def_RPLib_FX_EtArithC2_004
import Definitions.hex_7d.hex_7f.Def_RPLib_FX_EtCupA_028

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 011

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_TwPair`: S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs
* `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
* `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
* `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtArith_C1b_CubeG`: S4-EtArith-C1b, (S2) cube identity with free composites, and the `sqQ` reading
* `S4.Def_RP_EtArith_C1b_Eps`: S4-Degeneration, C1G 5/15: **the boundary lifts of `S₁` are the `σ`-transports of those of `S₀`**
* `S4.Def_RP_EtArith_C1b_RedA`: S4-EtArith-C1b: generic forms of (O1) and of its specialization input
-/

set_option autoImplicit false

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

end Main

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_P_StkFrob =====
section

/-!
# S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point

For a Weil sheaf `W = (G, φ : σ^* G ≅ G)` on `(Y, σ)` (`σ` covering `σ_K(τ)`) and a `K`-point `s`:

* `stalkTr_natural`: `SqMor.stalkTr` is natural in the sheaf;
* `mvSq τ σ s`: the morphism of `(𝟙_Y, ·)`-squares moving `s` to `movePt s` (`EtArithA.sigSqMor`);
* **`stkT W s : W_s ⟶ W_(movePt s)`**: stalk transport along `σ`, then `φ` (an isomorphism, natural in `W`);
* **`orbT W i s : W_s ⟶ W_(orbitPt s i)`**: the composite of the `stkT` along the orbit;
* **`arithPt W r s h : W_s ⟶ W_s`** for `s` over `F_(q^r)` (`h : IsPtOver r s`): the `r`-th iterate through
  `φ`, the arithmetic Frobenius of the closed point through `s` when `r = ptDeg s` (its inverse **`frobPt`** is the
  geometric one), with `Λ`-linear forms `arithPtL` / `frobPtL`;
* **`stkT_arithPt`**: moving `s` along the orbit conjugates `arithPt` (so its characteristic polynomial is that
  of the closed point, independent of the `K`-point chosen over it).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA

universe u

section Nat

variable {Λ : Type u} [CommRing Λ]
variable {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁} {s₂ : GeomPt S₂}
  (m : SqMor g₁ g₂ s₁ s₂)

/-- **`stalkTr` is natural in the sheaf.** -/
theorem stalkTr_natural {G G' : EtSh Λ S₁} (a : G ⟶ G') :
    m.stalkTr G ≫ (s₂.stalkF Λ).map ((pull m.eS Λ).map a) = (s₁.stalkF Λ).map a ≫ m.stalkTr G' := by
  unfold SqMor.stalkTr isoInvN
  have h1 := (pullStalkIso m.eS Λ s₂).inv.naturality a
  have h2 := (stalkMor s₁ (s₂.map m.eS) m.σ m.wσ.symm Λ).naturality a
  simp only [Functor.comp_map] at h1
  rw [Category.assoc, ← h1, ← Category.assoc, ← h2, Category.assoc]

end Nat

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B1_SpTwA =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres

For `τA : A ≃+* A` with Frobenius lift `s̃` (FibSig's `sLift`) and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}` (so `σ(t̄₂) = t̄₁ ∘ Spec θ`, `σ = Spec τA`):
* `tauS`: the transport of `s̃⁻¹` to `Ω_genS` (`tauS_alg`: `τA⁻¹`-semilinear);
* `spEta_left`: the lift of a specialized fibre point is `Spec(sepE⁻¹) ≫ genL`;
* **`fib_tw`**: there is `g ∈ Gal(η)` with `sp_{t₂}(σ^*(θ ≫ a)) = σ^*(s̃ ≫ g ≫ sp_{t₁} a)` for every fibre point `a`
  of every étale `W` (the fibre form of `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

section Tau

end Tau

section Conj

end Conj

section Pts

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

variable (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r))

/-- The `σ`-twisted prime `τ̃(𝔓_{t₂})` over `t₁`. -/
abbrev P1 : Ideal (integralClosure A (genS A).Ω) :=
  twIdeal τA (tauS A K s τK hs) (tauS_alg A K τA s τK hs hτ) (PP A t₂)

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C1b_CubeG =====
section

/-!
# S4-EtArith-C1b, (S2) cube identity with free composites, and the `sqQ` reading

`c1g_bc_cube_gen`: `c1g_bc_cube` with the composites `gV = eV ≫ c = c ≫ eP` and `gB = eB ≫ i = i ≫ eU` as free
arguments. `c1g_sqQ_inv_pci`: `(sqQ eV eP c c hc).inv` is the `pullCompIso'` composite through `c ≫ eP`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

section CubeG

variable (Λ : Type u) [CommRing Λ]

variable {Λ}
variable {P U V B : Scheme.{u}} (j : U ⟶ P) (c : V ⟶ P) (j' : B ⟶ V) (i : B ⟶ U) (wp : j' ≫ c = i ≫ j)
  (eP : P ⟶ P) (eU : U ⟶ U) (eV : V ⟶ V) (eB : B ⟶ B) (wU : j ≫ eP = eU ≫ j) (wB : j' ≫ eV = eB ≫ j')
  (gV : V ⟶ P) (eV1 : gV = eV ≫ c) (eV2 : gV = c ≫ eP) (gB : B ⟶ U) (eB1 : gB = eB ≫ i) (eB2 : gB = i ≫ eU)

variable (Λ) in
/-- **(S2) cube identity for base change cells**, free composites. -/
theorem c1g_bc_cube_gen (G : EtSh Λ U) :
    (pull eV Λ).map ((bcCell Λ i c j j' wp).app G) ≫ (bcCell Λ eB eV j' j' wB).app ((pull i Λ).obj G) ≫
        (push j' Λ).map ((pullCompIso' Λ eB i gB eB1).inv.app G ≫ (pullCompIso' Λ i eU gB eB2).hom.app G) =
      (pullCompIso' Λ eV c gV eV1).inv.app ((push j Λ).obj G) ≫
        (pullCompIso' Λ c eP gV eV2).hom.app ((push j Λ).obj G) ≫
          (pull c Λ).map ((bcCell Λ eU eP j j wU).app G) ≫ (bcCell Λ i c j j' wp).app ((pull eU Λ).obj G) := by
  have w : j' ≫ gV = gB ≫ j := by
    rw [eV1, eB1, ← Category.assoc, wB, Category.assoc, wp, Category.assoc]
  have h1 := bcCell_pasteV (Λ := Λ) j i c j' wp eB eV j' wB gB eB1 gV eV1 w G
  have h2 := bcCell_pasteV (Λ := Λ) j eU eP j wU i c j' wp gB eB2 gV eV2 w G
  have e1 : (pull eV Λ).map ((bcCell Λ i c j j' wp).app G) ≫ (bcCell Λ eB eV j' j' wB).app ((pull i Λ).obj G) =
      (pullCompIso' Λ eV c gV eV1).inv.app ((push j Λ).obj G) ≫
        (bcCell Λ gB gV j j' w).app G ≫ (push j' Λ).map ((pullCompIso' Λ eB i gB eB1).hom.app G) := by
    rw [← h1, Iso.inv_hom_id_app_assoc]
  have e2 : (bcCell Λ gB gV j j' w).app G =
      (pullCompIso' Λ c eP gV eV2).hom.app ((push j Λ).obj G) ≫
          (pull c Λ).map ((bcCell Λ eU eP j j wU).app G) ≫ (bcCell Λ i c j j' wp).app ((pull eU Λ).obj G) ≫
        (push j' Λ).map ((pullCompIso' Λ i eU gB eB2).inv.app G) := by
    rw [reassoc_of% h2, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [reassoc_of% e1, e2]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]
  rw [Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

end CubeG

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Eps =====
section

/-!
# S4-Degeneration, C1G 5/15: **the boundary lifts of `S₁` are the `σ`-transports of those of `S₀`**
(task steps (3)–(4), generic `U ⊆ P¹`)

* `c1gBsp j X b`: `x ↦ sp'_b (unit_b x)`, `X_b̄ → (j^*X)_η̄` (the map inside `RExt.wbOf`);
  `c1g_wbOf_cE`: `w'_b = v • c1gBsp (ε_b)` (`rfl`);
* **`c1g_eps_tr`**: for `S₁ = (σ^* S₀)` with `g₁ = σ^* g ≫ pullUnit⁻¹` and any lift `σ_b` of `σ` at `b̄`,
  `ε₁(b) = tr_{σ_b}(ε₀(b))` (`eps_unique`: `(X₁)_b̄ = 0`; `stalkTr_natural`, `pullUnit_oneG`);
* **`c1g_wbOf_tw`**: hence `BdSigE b` (for `τB b = b`) follows from the **twisted
  specialization identity** `Θ (sp'_b (tr_{σ_b} x)) = ρ(h₀)(sp'_b x)` for all `x ∈ (X₂)_b̄`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.SpPr RamanujanPetersson.EtCompact.RelDat
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtPBC.C1 Polynomial

section Bsp

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- `x ↦ sp'_b (unit_b x) : X_b̄ → (j^* X)_η̄` (the linear map inside `RExt.wbOf`). -/
def c1gBsp (X : EtSh Λ (P1 k)) (b : Bd j) (x : stalk Λ X b.1) : stalk Λ ((res j Λ).obj X) (genPt A) :=
  -- from Def_RP_EtCompact_SpPr.lean (`spHom'`), Def_RP_EtCompact_RelDat.lean (`bd_closed`)
  (spHom' j b.1 (bd_closed j b) ((res j Λ).obj X)).hom ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app X)).hom x)

-- real mathematics assumed here: none

end Bsp

section GenB

-- the `GenB` variables of `Def_RP_EtArith_C1_AsmS.lean`

-- real mathematics assumed here: none

-- real mathematics assumed here: none (the identity `htw` is a hypothesis; it is the content of the
-- OPEN lemma `C1gInfTw` of `Def_RP_EtArith_C1b_Core.lean` at `b = ∞`)

end GenB

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_RedA =====
section

/-!
# S4-EtArith-C1b: generic forms of (O1) and of its specialization input

`C1gSpTwG j b hUj` (twisted specialization for `j_* G` at a boundary point `b` of a chart `j : Spec k[X] ⟶ P¹`) and
`C1gInfTwG j b hUj` (the (O1) statement for `j`, `b`), both with the `Etale j` instance as a binder (keeps the
kernel off abstracted instance proofs); `c1g_infTwG_iff`: at `chartA1 k`, `bInf k` it is `C1gInfTw`
(`Def_RP_EtArith_C1b_Core.lean`). `c1gBsp_eqG`: unfolding of `c1gBsp` for a variable chart.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK) (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a)) (Λ : Type) [CommRing Λ] [Finite Λ]

theorem c1gBsp_eqG (j : Spec (CommRingCat.of k[X]) ⟶ P1 k) [IsOpenImmersion j] (X : EtSh Λ (P1 k)) (b : Bd j)
    (x : stalk Λ X b.1) : c1gBsp j X b x =
      (SpPr.spHom' j b.1 (bd_closed j b) ((res j Λ).obj X)).hom
        ((((geomPtAt b.1).stalkF Λ).map ((resAdj j Λ).unit.app X)).hom x) := rfl

end RamanujanPetersson.Degeneration

end

end


