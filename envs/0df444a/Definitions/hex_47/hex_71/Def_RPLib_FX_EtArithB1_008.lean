-- Prove2me | Definitions.hex_47.hex_71.Def_RPLib_FX_EtArithB1_008
-- name    : RPLib_FX_EtArithB1_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:54:20.970062+00:00
-- url     : https://prove2.me/theorems/47713514-3b40-52a6-aee4-3881097cdb8a
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 008
-- statement:
--   File 008 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_EtArith_B1_TwPair`: S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs
--   * `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_2b.hex_5e.Def_RPLib_FX_EtArithB1_007

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 008

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_EtArith_B1_TwPair`: S4-EtArith-B1 (8) FrobW, step F2b-1: coefficient twists of standard étale pairs
* `S4.Def_RP_EtArith_B1_FibSig`: S4-EtArith-B1, PI1-SIGMA (ii): `σ`-naturality of `fibRep`
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
-/

set_option autoImplicit false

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

theorem unrIn_of_algEquiv {L₁ : IntermediateField K Ω₁} {L₂ : IntermediateField K Ω₂} (e : L₁ ≃ₐ[K] L₂)
    (h : UnrIn A K Ω₁ L₁) : UnrIn A K Ω₂ L₂ := by
  obtain ⟨hfd, hgal, hun⟩ := h
  refine ⟨LinearEquiv.finiteDimensional e.toLinearEquiv, IsGalois.of_algEquiv e, ?_⟩
  exact inertia_eq_bot_of_equiv₂ (intClMap (A := A) e) (AlgEquiv.autCongr e) (intClMap_smul e) hun

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

end MemMax

end

end Lefschetz
end RamanujanPetersson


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

end Pair

section Lift

variable {R : Type u} [CommRing R] (τ : R ≃+* R) (P : StandardEtalePair R)
  {Ω₁ Ω₂ : Type*} [Field Ω₁] [Field Ω₂] [Algebra R Ω₁] [Algebra R Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (τt : Ω₂ ≃+* Ω₁) (hτt : ∀ r, τt (algebraMap R Ω₂ (τ r)) = algebraMap R Ω₁ r)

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

/-- `Spec s̃⁻¹`. -/
def sigSpInv : Spec (CommRingCat.of (SeparableClosure (genField A))) ⟶
    Spec (CommRingCat.of (SeparableClosure (genField A))) :=
  Spec.map (CommRingCat.ofHom ((sLift A K s τK hs).symm :
    SeparableClosure (genField A) →+* SeparableClosure (genField A)))

include hτ in
theorem sigSp_comp_aux :
    Spec.map (CommRingCat.ofHom (sLift A K s τK hs : SeparableClosure (genField A) →+* SeparableClosure (genField A)))
        ≫ Spec.map (CommRingCat.ofHom (iotaG A)) =
      Spec.map (CommRingCat.ofHom (iotaG A)) ≫ Spec.map (CommRingCat.ofHom (τA : A →+* A)) := by
  rw [specMap_comp', specMap_comp']
  congr 2
  exact RingHom.ext fun a => sLift_iotaG A K τA s τK hs hτ a

include hτ in
/-- **`Spec s̃ : η̄ ⟶ σ ∘ η̄`** over `Spec A`. -/
theorem sigSp_comp : sigSp A K s τK hs ≫ (geomPtAt (genPt A)).pt = (sigPt A τA).pt := by
  show _ = (geomPtAt (genPt A)).pt ≫ (EtArithA.specAut τA).hom
  rw [← specMap_iotaG, EtArithA.specAut_hom]
  exact sigSp_comp_aux A K τA s τK hs hτ

theorem sigSp_sigSpInv : sigSp A K s τK hs ≫ sigSpInv A K s τK hs = 𝟙 _ := by
  rw [sigSp, sigSpInv, specMap_comp', ← Spec.map_id]
  congr 2
  exact RingHom.ext fun x => (sLift A K s τK hs).apply_symm_apply x

end Pt

section Fib

end Fib

end

end EtArithB1
end RamanujanPetersson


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

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))

/-- **`τ̃ = sepE ∘ s̃⁻¹ ∘ sepE⁻¹`** on `Ω_genS`. -/
def tauS : (genS A).Ω ≃+* (genS A).Ω :=
  (sepE A).symm.trans ((sLift A K s τK hs).symm.trans (sepE A))

theorem tauS_symm_apply (x : (genS A).Ω) :
    (tauS A K s τK hs).symm x = sepE A (sLift A K s τK hs ((sepE A).symm x)) := rfl

include hτ in
theorem tauS_alg (a : A) :
    tauS A K s τK hs (algebraMap A (genS A).Ω (τA a)) = algebraMap A (genS A).Ω a := by
  change sepE A ((sLift A K s τK hs).symm ((sepE A).symm (algebraMap A (genS A).Ω (τA a)))) = _
  rw [sepE_symm_alg, ← sLift_iotaG A K τA s τK hs hτ a, RingEquiv.symm_apply_apply, ← sepE_symm_alg]
  exact RingEquiv.apply_symm_apply (sepE A) _

/-- `Spec(sepE⁻¹) ≫ Spec(τ̃⁻¹) = Spec s̃ ≫ Spec(sepE⁻¹)`. -/
theorem specMap_tauS_symm :
    Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) ≫
      Spec.map (CommRingCat.ofHom ((tauS A K s τK hs).symm : (genS A).Ω →+* (genS A).Ω)) =
    sigSp A K s τK hs ≫ Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (genPt A)))) := by
  rw [sigSp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  change (sepE A).symm (sepE A (sLift A K s τK hs ((sepE A).symm x))) = sLift A K s τK hs ((sepE A).symm x)
  exact RingEquiv.symm_apply_apply _ _

end Tau

section Conj

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]

/-- **Primes of `integralClosure A Ω_genS` over one prime of `A` are conjugate by some `conj g`.** -/
theorem exists_conj_of_primes (P Q : Ideal (integralClosure A (SeparableClosure (κ0 A)))) [P.IsPrime] [Q.IsPrime]
    (h : P.comap (algebraMap A (integralClosure A (SeparableClosure (κ0 A)))) =
      Q.comap (algebraMap A (integralClosure A (SeparableClosure (κ0 A))))) :
    ∃ g : Gal (genPt A), ∀ b, b ∈ P ↔ galB (conj A g) b ∈ Q := by
  obtain ⟨σ', hσ'⟩ := exists_galB_conj A (κ0 A) (SeparableClosure (κ0 A)) P Q h
  have hf : ∀ x : κ0 A, σ' (algebraMap (κ0 A) (SeparableClosure (κ0 A)) x) =
      algebraMap (κ0 A) (SeparableClosure (κ0 A)) x := by
    have e := IsLocalization.ringHom_ext (nonZeroDivisors A) (S := κ0 A)
      (j := (σ' : SeparableClosure (κ0 A) →+* SeparableClosure (κ0 A)).comp
        (algebraMap (κ0 A) (SeparableClosure (κ0 A))))
      (k := algebraMap (κ0 A) (SeparableClosure (κ0 A))) (RingHom.ext fun a => by
        simp only [RingHom.comp_apply, RingHom.coe_coe]
        rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes])
    exact fun x => congrArg (fun f => f x) e
  obtain ⟨g, hg⟩ := conj_surj A (AlgEquiv.ofRingEquiv (f := σ'.toRingEquiv) hf)
  refine ⟨g, fun b => (hσ' b).trans ?_⟩
  have e : galB σ' b = galB (conj A g) b :=
    Subtype.ext ((galB_coe σ' b).trans ((hg (b : SeparableClosure (κ0 A))).symm.trans (galB_coe (conj A g) b).symm))
  exact Iff.of_eq (congrArg (· ∈ Q) e)

end Conj

section Pts

end Pts

end RamanujanPetersson.EtArithB1

end


end


