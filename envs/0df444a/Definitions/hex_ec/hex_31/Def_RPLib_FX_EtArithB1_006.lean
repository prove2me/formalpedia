-- Prove2me | Definitions.hex_ec.hex_31.Def_RPLib_FX_EtArithB1_006
-- name    : RPLib_FX_EtArithB1_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:51:07.492858+00:00
-- url     : https://prove2.me/theorems/ec316cd2-0a74-5cb6-a309-5e1e4dfb36fc
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 006
-- statement:
--   File 006 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
--   * `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
--   * `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
--   * `S4.Def_RP_EtArith_B1_ExtG`: S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_de.hex_f5.Def_RPLib_FX_EtArithB1_003
import Definitions.hex_62.hex_66.Def_RPLib_FX_EtArithB1_004

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 006

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Kummer_Const`: S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory
* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
* `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
* `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtSpecial_Chart`: S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart
* `S4.Def_RP_EtArith_B1_ExtG`: S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Kummer_Const =====
section

/-!
# S4-Kummer, part 3: constants are unramified; `μ_N ⊆ K_U`; the curve form of Kummer theory

`K` of characteristic `p`, `q = p ^ e` (`e > 0`), `A` any ring with `K = Frac`-like algebra `A → K` (no hypothesis on
`A` is needed: constant extensions are unramified over every `A`).

* `constLevel K p k = K(roots of X^(p^k) - X)` is a finite Galois subextension of `K̄/K` with trivial inertia at every
  prime of the integral closure of `A` (`constLevel_mem_unramSet`): an inertia element `σ` moves a root `s` to a root,
  `σ s - s` is again a root (Frobenius is additive), hence `0` or a unit, and it lies in the prime;
* `mem_maxUnram_of_isConst`: every constant of `K̄` lies in `K_U = maxUnram A K`;
* `exists_zeta`: for `N` prime to `p` there is a primitive `N`-th root of unity `ζ ∈ K_U` which is a constant;
  `zeta_fixed`: `π₁^geo` fixes it; `frobLift_zeta`: an arithmetic Frobenius lift sends `ζ ↦ ζ ^ q`;
* `curveKummerEquiv`: `H¹(U ⊗ 𝔽̄, ZMod N) ≃ rad / (π₁^geo-fixed units)`, and `geomFrobH1_kclass`:
  `F [kchar α] = q • [kchar (φ⁻¹ α)]` for the GEOMETRIC Frobenius of `Def_RP_CurveCoh_Curve` (review R4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh Polynomial

noncomputable section

section Level

end Level

section Zeta

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
  {e : ℕ} (he : 0 < e) (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)

include he hN in
/-- `K_U` contains a primitive `N`-th root of unity which is a constant. -/
theorem exists_zeta : ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ N ∧ IsConst (p ^ e) ζ := by
  have : NeZero (N : AlgebraicClosure K) :=
    ⟨by rw [← map_natCast (algebraMap K (AlgebraicClosure K))]; exact (_root_.map_ne_zero _).2 hN⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic N (AlgebraicClosure K))
    (degree_cyclotomic_pos N (AlgebraicClosure K) (NeZero.pos N)).ne'
  have hzp : IsPrimitiveRoot z N := isRoot_cyclotomic_iff.1 hz
  have hpow : z ^ ((p ^ e) ^ Nat.totient N) = z := by
    have h := Nat.ModEq.pow_totient (coprime_q K p N hN (e := e))
    unfold Nat.ModEq at h
    rw [← pow_mod_N hzp, h, pow_mod_N hzp, pow_one]
  have htot : 0 < Nat.totient N := Nat.totient_pos.2 (NeZero.pos N)
  have hmem : z ∈ maxUnram A K := mem_maxUnram_of_isConst A he ⟨_, htot, hpow⟩
  refine ⟨⟨z, hmem⟩, ?_, ⟨_, htot, Subtype.ext hpow⟩⟩
  exact (IsPrimitiveRoot.map_iff_of_injective (ζ := (⟨z, hmem⟩ : maxUnram A K)) (f := (maxUnram A K).val)
    Subtype.val_injective).1 hzp

end Zeta

section Curve

end Curve

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrTower =====
section

/-!
# S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure

`IsUnramifiedSub A K L` asks that the inertia groups of `Gal(L/K)` on the integral closure of `A` in `L` vanish.
If `R → S → K` is a tower with `S` integral over `R`, the integral closures of `R` and `S` in `L` are the same
subring of `L` (as `Gal(L/K)`-rings), so `unramSet S K = unramSet R K` and `maxUnram S K = maxUnram R K`.
Applications: `maxUnram (Rfin 𝔽_q F) F = maxUnram 𝔽_q[X] F`, and for a covering function field `E` with full
constant field `k'` (L4a) `maxUnram (Rfin k' E) E = maxUnram 𝔽_q[X] E` (`k'[X]` is integral over `𝔽_q[X]`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism -/

section InertiaTransport

end InertiaTransport

/-! ### Integral towers `R → S → K` give the same `K_U` -/

section Tower

variable (R S K : Type) [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra R K] [Algebra S K]
  [IsScalarTower R S K] [Algebra.IsIntegral R S]

theorem intClEquiv_smul (L : IntermediateField K (AlgebraicClosure K)) (σ : L ≃ₐ[K] L)
    (y : integralClosure S L) : intClEquiv R S K L (σ • y) = σ • intClEquiv R S K L y :=
  Subtype.ext rfl

theorem isUnramifiedSub_iff_tower (L : IntermediateField K (AlgebraicClosure K)) :
    IsUnramifiedSub S K L ↔ IsUnramifiedSub R K L :=
  inertia_eq_bot_iff_of_equiv (intClEquiv R S K L) (intClEquiv_smul R S K L)

theorem unramSet_eq_tower : unramSet S K = unramSet R K := by
  ext L
  exact and_congr Iff.rfl (and_congr Iff.rfl (isUnramifiedSub_iff_tower R S K L))

theorem maxUnram_eq_tower : maxUnram S K = maxUnram R K := by
  rw [maxUnram_eq_sSup, maxUnram_eq_sSup, unramSet_eq_tower R S K]

end Tower

/-! ### Applications: `Rfin`, and `k'[X]` over `𝔽_q[X]` -/

section Apps

end Apps

end

end Lefschetz
end RamanujanPetersson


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

variable (𝔓₂ : Ideal (integralClosure R Ω₂))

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

-- ===== S4.Def_RP_EtPi1Geo_Disc =====
section

/-!
# S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures

`ζ` with `ζ ^ p ^ n = ζ` (a "constant") over a field `L'` of characteristic `p`, `R ⊆ L'` integrally closed with
fraction field `L'`: every `x ∈ L'⟮ζ⟯` integral over `R` lies in `R[ζ]` (**`mem_adjoin_of_pow_eq_self`**).
The discriminant of the power basis of `ζ` is a nonzero constant (`discr_pow_eq_self`), hence a unit of `R`, and
`Algebra.discr_mul_isIntegral_mem_adjoin` applies.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField

noncomputable section

section Disc

variable {L' Ω : Type} [Field L'] [Field Ω] [Algebra L' Ω] (p : ℕ) [hp : Fact p.Prime] [CharP L' p]

variable {R : Type} [CommRing R] [Algebra R L'] [Algebra R Ω] [IsScalarTower R L' Ω]
  [IsIntegrallyClosed R] [IsFractionRing R L']

/-- **Adjoining a constant**: an element of `L'⟮ζ⟯` integral over `R` lies in `R[ζ]`. -/
theorem mem_adjoin_of_pow_eq_self {ζ : Ω} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ p ^ n = ζ) {x : Ω} (hx : x ∈ L'⟮ζ⟯)
    (hxi : IsIntegral R x) : x ∈ Algebra.adjoin R {ζ} := by
  have hi : IsIntegral L' ζ := isIntegral_of_pow_eq_self p hn hζ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap L' Ω).injective p
  have hsep : IsSeparable L' ζ := by
    have h1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
    refine Polynomial.Separable.of_dvd (galois_poly_separable p (p ^ n) (dvd_pow_self p hn.ne')) ?_
    exact minpoly.dvd L' ζ (by rw [map_sub, map_pow, aeval_X, hζ, sub_self])
  have : Algebra.IsSeparable L' L'⟮ζ⟯ := (isSeparable_adjoin_simple_iff_isSeparable L' Ω).2 hsep
  have : FiniteDimensional L' L'⟮ζ⟯ := adjoin.finiteDimensional hi
  set pb := adjoin.powerBasis hi with hpb
  set d := Algebra.discr L' pb.basis
  have hgen : pb.gen = AdjoinSimple.gen L' ζ := adjoin.powerBasis_gen hi
  let f : L'⟮ζ⟯ →ₐ[R] Ω := (L'⟮ζ⟯).val.restrictScalars R
  have hf : Function.Injective f := (L'⟮ζ⟯).val.toRingHom.injective
  have hgi : IsIntegral R pb.gen := by
    rw [← isIntegral_algHom_iff f hf, hgen]
    exact isIntegral_of_pow_eq_self p hn hζ
  have hzi : IsIntegral R (⟨x, hx⟩ : L'⟮ζ⟯) := by
    rw [← isIntegral_algHom_iff f hf]
    exact hxi
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin L' (B := pb) hgi hzi
  -- `d` is a unit of `R`
  have hd0 : d ≠ 0 := Algebra.discr_not_zero_of_basis L' pb.basis
  have hdi : IsIntegral R d := Algebra.discr_isIntegral L' fun i => by
    rw [PowerBasis.coe_basis]
    exact hgi.pow _
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hdi
  have hdp : d ^ p ^ n = d := discr_pow_eq_self p hζ hi
  have h2 : 2 ≤ p ^ n := (Nat.one_lt_pow hn.ne' hp.out.one_lt)
  have hinv : algebraMap R L' (r ^ (p ^ n - 2)) * d = 1 := by
    rw [map_pow, hr, ← pow_succ]
    have : p ^ n - 2 + 1 = p ^ n - 1 := by omega
    rw [this]
    have h3 : d ^ (p ^ n - 1) * d = d * 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hdp, mul_one]
    exact mul_right_cancel₀ hd0 (by rw [h3, mul_comm, one_mul])
  have hx' : (⟨x, hx⟩ : L'⟮ζ⟯) ∈ Algebra.adjoin R {pb.gen} := by
    have := Subalgebra.smul_mem _ hmem (r ^ (p ^ n - 2))
    rwa [← algebraMap_smul L', smul_smul, hinv, one_smul] at this
  have hmap : x ∈ (Algebra.adjoin R {pb.gen}).map f := Subalgebra.mem_map.2 ⟨_, hx', rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton, hgen] at hmap
  exact hmap

end Disc

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_FunB =====
section

/-!
# S4-EtPi1, O8 (part 2): functoriality of `π₁`

`A → A'`, `K → K'` compatible, `ι : K̄ →ₐ[K] K̄'`.

* `jι : K_U(A) →ₐ[K] K_U(A')` (`map_mem_maxUnram`);
* `pi1Fun ι : π₁(A') →* π₁(A)`, `σ ↦ σ|_{K_U(A)}` (restriction to the normal subextension `jι(K_U(A))`),
  characterized by `jι (pi1Fun ι σ y) = σ (jι y)` (`pi1Fun_apply`, `pi1Fun_eq_iff`);
* `pi1Fun_continuous`; `pi1Fun_mem_pi1geo` (geometric to geometric); `pi1Fun_isFrobLift` (Frobenius lifts to
  Frobenius lifts); `pi1Fun_comp` (composition along `A → A' → A''`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open GalCover CurveCoh

noncomputable section

section FunB

variable {A K A' K' : Type} [CommRing A] [Field K] [Algebra A K]
  [CommRing A'] [Field K'] [Algebra A' K'] [Algebra K K'] [Algebra A A'] [Algebra A K']
  [IsScalarTower A K K'] [IsScalarTower A A' K']
  (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K')

/-- **Functoriality of `π₁`**: `π₁(A') → π₁(A)`. -/
def pi1Fun : Pi1 A' K' →* Pi1 A K :=
  letI : Algebra (maxUnram A K) (maxUnram A' K') := (jι ι).toRingHom.toAlgebra
  haveI : IsScalarTower K (maxUnram A K) (maxUnram A' K') := IsScalarTower.of_algHom (jι ι)
  (AlgEquiv.restrictNormalHom (maxUnram A K)).comp
    (MonoidHom.mk' (fun σ : Pi1 A' K' => σ.restrictScalars K) (fun _ _ => AlgEquiv.ext fun _ => rfl))

theorem pi1Fun_apply (σ : Pi1 A' K') (y : maxUnram A K) : jι ι (pi1Fun ι σ y) = σ (jι ι y) := by
  letI : Algebra (maxUnram A K) (maxUnram A' K') := (jι ι).toRingHom.toAlgebra
  haveI : IsScalarTower K (maxUnram A K) (maxUnram A' K') := IsScalarTower.of_algHom (jι ι)
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) (maxUnram A K) y

theorem pi1Fun_eq_iff (σ : Pi1 A' K') (τ : Pi1 A K) :
    pi1Fun ι σ = τ ↔ ∀ y, jι ι (τ y) = σ (jι ι y) := by
  constructor
  · rintro rfl y
    exact pi1Fun_apply ι σ y
  · intro h
    exact AlgEquiv.ext fun y => jι_injective ι ((pi1Fun_apply ι σ y).trans (h y).symm)

theorem pi1Fun_continuous : Continuous (pi1Fun (A := A) (A' := A') ι) := by
  refine continuous_of_continuousAt_one (pi1Fun ι) ?_
  intro s hs
  rw [map_one] at hs
  rw [Filter.mem_map]
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K (maxUnram A K) s).1 hs
  have := hF
  let b := Module.finBasis K F
  let W : Set (Pi1 A' K') := ⋂ i, (fixElt A' K' (jι ι (b i : maxUnram A K)) : Set (Pi1 A' K'))
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => fixElt_isOpen A' K' _
  have h1 : (1 : Pi1 A' K') ∈ W := Set.mem_iInter.2 fun i => (fixElt A' K' _).one_mem
  refine Filter.mem_of_superset (hW.mem_nhds h1) ?_
  intro σ hσ
  have hσ' : ∀ i, pi1Fun ι σ (b i : maxUnram A K) = (b i : maxUnram A K) := by
    intro i
    have h : σ (jι ι (b i : maxUnram A K)) = jι ι (b i : maxUnram A K) := Set.mem_iInter.1 hσ i
    exact jι_injective ι ((pi1Fun_apply ι σ _).trans h)
  apply hFs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hlin : (pi1Fun ι σ).toLinearMap ∘ₗ F.val.toLinearMap = F.val.toLinearMap :=
    b.ext fun i => hσ' i
  exact LinearMap.congr_fun hlin ⟨x, hx⟩

end FunB

section Comp

end Comp

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Cmp =====
section

/-!
# S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification

`A'` a domain with fraction field `F` (characteristic `p`), `FK ⊇ F` algebraic and generated by constants
(`hgen`), `AK` an `A'`-algebra integral over `A'` with `AK → FK` (e.g. `A'_K = K ⊗ A'`, `FK = Frac A'_K`).
* `phiFK : FK →ₐ[F] F̄`, `iotaK : F̄ ≃ₐ[F] F̄K` (`FK`-linear for `phiFK`);
* `jι` (S4-EtPi1) is bijective (`jK_surjective`, by the descent `mem_maxUnram_of_unrIn_const`);
  **`iota : maxUnram AK FK ≃ₐ[F] maxUnram A' F`** its inverse, `iota_algebraMap` (`ι` is `phiFK` on `FK`);
* **`cmp : Pi1 AK FK ≃ₜ* pi1geo A' F q`** (`q = p ^ e`, `FK` containing the constants of `F̄K`: `hcl`),
  **`cmp_apply`**: `cmp g x = iota (g (iota.symm x))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Cmp

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

theorem iotaK_phiFK (c : FK) : iotaK F FK (phiFK F FK c) = algebraMap FK (AlgebraicClosure FK) c := by
  letI := algFK F FK
  haveI := towerFK F FK
  haveI : IsAlgClosure FK (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) FK⟩
  exact (IsAlgClosure.equiv FK (AlgebraicClosure F) (AlgebraicClosure FK)).commutes c

variable (q : ℕ)

omit hp [IsDomain A'] [IsFractionRing A' F] [CharP F p] [Algebra.IsIntegral A' AK] in
theorem pi1Fun_mem_pi1geo_K (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK) :
    EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom σ ∈ pi1geo A' F q := by
  refine (mem_pi1geo A' F q _).2 fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := hq
  have hx' : IsConst p x := (isConst_pow_iff p he x).1 hx
  have hx2 : IsConst p (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom x) :=
    hx'.map (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom)
  obtain ⟨c, hc⟩ := hcl _ (hx2.map (maxUnram AK FK).val)
  have h1 : EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom x = algebraMap FK (maxUnram AK FK) c :=
    Subtype.ext hc.symm
  apply EtPi1.jι_injective (A := A') (A' := AK) (iotaK F FK).toAlgHom
  rw [EtPi1.pi1Fun_apply, h1, AlgEquiv.commutes]

/-- `π₁(AK) → π₁^geo(A')`, `σ ↦ ι σ ι⁻¹`. -/
def cmpHom (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Pi1 AK FK →* pi1geo A' F q :=
  (EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom).codRestrict (pi1geo A' F q)
    (pi1Fun_mem_pi1geo_K p A' F FK AK q hq hcl)

theorem cmpHom_coe (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK) :
    (cmpHom p A' F FK AK q hq hcl σ : Pi1 A' F) = EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom σ :=
  rfl

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtSpecial_Chart =====
section

/-!
# S4-EtSpecial (COSP-LISSE), part 1: stalk maps of point morphisms on a trivialising chart

`h : Y ⟶ X` etale with `e : h^* F ≅ M_Y`, and `V = chartV h` the chart as an object of `X.Etale`.

* `chartSec h F M e : M →ₗ[Λ] F(V)`: the section of `F` over the chart given by a constant.
* **`germ_bijective`**: for EVERY geometric point `P` of `X` and every lift `b` of `P` into `V`,
  `n ↦ germ_(V, b) (chartSec n)` is a bijection `M → F_P` (through `resFibIso`, the stalk of `e` and
  `constStalkIso` at the geometric point of `Y` underlying `b`; `germ_bijective_aux`).
* `sheafFiber_germ`: the stalk map of a morphism of points `f : P ⟶ Q` sends the germ at `(W, a)` to the germ
  at `(W, f a)`.
* **`sheafFiber_bijective`**: the stalk map `F_Q ⟶ F_P` of any `f : P ⟶ Q` is bijective once `Q` lifts into a
  trivialising chart (both sides are `M` through `chartSec`).
* `LisseAt F x` (some etale chart through `x` trivialises `F`), `IsLocConst.lisseAt`, `IsLisse.lisseAt`,
  **`sheafFiber_bijective_of_lisseAt`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

namespace RamanujanPetersson.EtSpecial

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

section Chart

variable {X Y : Scheme.{u}} (h : Y ⟶ X) [Etale h] (F : EtSh Λ X) (M : ModuleCat.{u} Λ)
  (e : (pull h Λ).obj F ≅ constSh Λ Y M)

theorem chartSec_germ_bijective (t : GeomPt Y) :
    Function.Bijective (fun n : M =>
      ((t.map h).point.toPresheafFiber (chartV h) (liftX h t t.top) F.obj).hom (chartSec h F M e n)) := by
  have : (fun n : M =>
      ((t.map h).point.toPresheafFiber (chartV h) (liftX h t t.top) F.obj).hom (chartSec h F M e n)) =
      ((constStalkIso Λ t M).symm ≪≫ (t.stalkF Λ).mapIso (chartE h F M e) ≪≫ resFibIso h t Λ F).hom.hom :=
    funext (chartSec_germ h F M e t)
  rw [this]
  exact bijective_of_iso _

/-- The bijection at a fibre point whose underlying morphism is `l` with `l ≫ h = p`. -/
theorem germ_bijective_aux (Ω : Type u) [Field Ω] [IsSepClosed Ω] (l : Spec (CommRingCat.of Ω) ⟶ Y)
    (p : Spec (CommRingCat.of Ω) ⟶ X) (hp : l ≫ h = p) (b : (GeomPt.mk Ω p).point.fiber.obj (chartV h))
    (hb : ((GeomPt.mk Ω p).liftOf b).left = l) :
    Function.Bijective (fun n : M =>
      ((GeomPt.mk Ω p).point.toPresheafFiber (chartV h) b F.obj).hom (chartSec h F M e n)) := by
  subst hp
  have hb' : b = liftX h (GeomPt.mk Ω l) (GeomPt.mk Ω l).top := Over.OverMorphism.ext hb
  subst hb'
  exact chartSec_germ_bijective h F M e (GeomPt.mk Ω l)

/-- **Germs over a chart**: at every lift `b` of any geometric point into the chart, the germs of the constant
sections `chartSec n` give a bijection `M → F_P`. -/
theorem germ_bijective (P : GeomPt X) (b : P.point.fiber.obj (chartV h)) :
    Function.Bijective (fun n : M => (P.point.toPresheafFiber (chartV h) b F.obj).hom (chartSec h F M e n)) := by
  have hw : (P.liftOf b).left ≫ (𝟙 Y ≫ h) = P.pt := Over.w (P.liftOf b)
  have hw' : (P.liftOf b).left ≫ h = P.pt :=
    (congrArg (fun z : Y ⟶ X => (P.liftOf b).left ≫ z) (Category.id_comp h).symm).trans hw
  cases P
  exact germ_bijective_aux h F M e _ _ _ hw' b rfl

end Chart

section Fiber

variable {X : Scheme.{u}}

/-- **The stalk map of any morphism of points `P ⟶ Q` is bijective** on a sheaf trivialised by an etale chart
into which `Q` lifts. -/
theorem sheafFiber_bijective {Y : Scheme.{u}} (h : Y ⟶ X) [Etale h] (F : EtSh Λ X) (M : ModuleCat.{u} Λ)
    (e : (pull h Λ).obj F ≅ constSh Λ Y M) {P Q : GeomPt X} (f : P.point ⟶ Q.point)
    (a : Q.point.fiber.obj (chartV h)) :
    Function.Bijective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom := by
  have hQ := germ_bijective h F M e Q a
  have hP := germ_bijective h F M e P (f.hom.app _ a)
  have hc : ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom ∘
      (fun n : M => (Q.point.toPresheafFiber (chartV h) a F.obj).hom (chartSec h F M e n)) =
      fun n : M => (P.point.toPresheafFiber (chartV h) (f.hom.app _ a) F.obj).hom (chartSec h F M e n) :=
    funext fun n => sheafFiber_germ f F (chartV h) a (chartSec h F M e n)
  exact (Function.Bijective.of_comp_iff
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom hQ).1 (hc ▸ hP)

variable (Λ)

variable {Λ}

/-- **The stalk map `F_x̄ ⟶ F_P` of any morphism of points `P ⟶ x̄` is bijective** when `F` is locally constant
at `x`. -/
theorem sheafFiber_bijective_of_lisseAt {F : EtSh Λ X} {x : X} {P : GeomPt X} (f : P.point ⟶ (geomPtAt x).point)
    (hF : LisseAt Λ F x) :
    Function.Bijective ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom := by
  obtain ⟨Y, h, _, y, hy, M, ⟨e⟩⟩ := hF
  have hy' : (chartV h).hom y = (geomPtAt x).center := by
    rw [center_geomPtAt]
    change (𝟙 Y ≫ h) y = x
    rw [Category.id_comp]
    exact hy
  obtain ⟨a⟩ := GeomPt.exists_fiber (geomPtAt x) (chartV h) y hy'
  exact sheafFiber_bijective h F M e f a

end Fiber

end RamanujanPetersson.EtSpecial

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtG =====
section

/-!
# S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)

`Ar` a profinite group, `H0 ≤ Ar` with a topological isomorphism `cmp : P ≃ₜ* H0`, `φ ∈ Ar` with
`cmp ∘ ad = Ad(φ) ∘ cmp`, a finite group `U`, `ρ0 : P →* U` with open kernel and `Φ ∈ U` with
`Φ ρ0(g) Φ⁻¹ = ρ0(ad g)`. Given open subgroups `O M ⊇ H0` detecting the degree mod `M`
(`φ^n ∈ O M → M ∣ n`) and density of `H0 ⊔ ⟨φ⟩`, there is a unique `ρ : Ar →* U` with open kernel,
`ρ ∘ cmp = ρ0` and `ρ φ = Φ`:
* `map_zpow_conj`, `iotaS` / `rhoS` (the semidirect product `P ⋊ ℤ` mapped to `Ar` and to `U`);
* `exists_V` (an open normal `V` with `ι⁻¹ V ⊆ ker ρS`), `surj_mk` (`P ⋊ ℤ ↠ Ar ⧸ V`);
* `exists_ext`, `extRep`, `extRep_cmp`, `extRep_phi`, `isOpen_ker_extRep`, `ext_unique`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB1.ExtG

section Conj

end Conj

section Ext

variable {Ar P U : Type} [Group Ar] [TopologicalSpace Ar] [IsTopologicalGroup Ar] [CompactSpace Ar]
  [TotallyDisconnectedSpace Ar] [Group P] [TopologicalSpace P] [Group U] [Finite U]
  {H0 : Subgroup Ar} (cmp : P ≃ₜ* H0) (φ : Ar) (ad : P ≃* P)
  (hcmp : ∀ g, (cmp (ad g) : Ar) = φ * cmp g * φ⁻¹)
  (ρ0 : P →* U) (Φ : U) (hΦ : ∀ g, Φ * ρ0 g = ρ0 (ad g) * Φ)

/-- An open normal `V` with `ι(x) ∈ V → ρS(x) = 1`. -/
theorem exists_V (hρ0 : IsOpen (ρ0.ker : Set P)) (O : ℕ → Subgroup Ar)
    (hO : ∀ M, 0 < M → IsOpen (O M : Set Ar)) (hgeoO : ∀ M, 0 < M → H0 ≤ O M)
    (hdeg : ∀ M (n : ℤ), 0 < M → φ ^ n ∈ O M → (M : ℤ) ∣ n) :
    ∃ V : Subgroup Ar, V.Normal ∧ IsOpen (V : Set Ar) ∧
      ∀ x, iotaS cmp φ ad hcmp x ∈ V → rhoS ad ρ0 Φ hΦ x = 1 := by
  obtain ⟨O1, hO1, hO1e⟩ := isOpen_induced_iff.mp (hρ0.preimage (map_continuous cmp.symm))
  have h1 : (1 : Ar) ∈ O1 := by
    have : (1 : H0) ∈ (Subtype.val ⁻¹' O1 : Set H0) := by
      rw [hO1e]; simp
    exact this
  obtain ⟨V1, hV1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO1 h1
  have : Finite (Ar ⧸ V1.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V1.isOpen'
  have hr0 : 0 < orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) :=
    (isOfFinOrder_of_finite _).orderOf_pos
  have hM : 0 < orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * Nat.card U :=
    Nat.mul_pos hr0 Nat.card_pos
  obtain ⟨V2, hV2⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (V1.isOpen'.inter (hO _ hM)) ⟨V1.toSubgroup.one_mem, (O _).one_mem⟩
  refine ⟨V2.toSubgroup, inferInstance, V2.isOpen', fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := hV2 hx
  rw [iotaS_apply] at hx1 hx2
  have hg : (cmp x.left : Ar) ∈ O _ := hgeoO (orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * Nat.card U)
    hM (cmp x.left).2
  have hφn : φ ^ (Multiplicative.toAdd x.right) ∈
      O (orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * Nat.card U) := by
    have := (O _).mul_mem ((O _).inv_mem hg) hx2
    rwa [inv_mul_cancel_left] at this
  obtain ⟨k, hk⟩ := hdeg _ _ hM hφn
  have hV1n : φ ^ (Multiplicative.toAdd x.right) ∈ V1.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, ← orderOf_dvd_iff_zpow_eq_one]
    exact ⟨Nat.card U * k, by rw [hk]; push_cast; ring⟩
  have hΦn : Φ ^ (Multiplicative.toAdd x.right) = 1 := by
    rw [hk, show ((orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * Nat.card U : ℕ) : ℤ) * k =
      ((Nat.card U : ℕ) : ℤ) * (orderOf (QuotientGroup.mk φ : Ar ⧸ V1.toSubgroup) * k) by push_cast; ring,
      zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  have hgV1 : (cmp x.left : Ar) ∈ O1 := by
    have := V1.toSubgroup.mul_mem hx1 (V1.toSubgroup.inv_mem hV1n)
    rw [mul_inv_cancel_right] at this
    exact hV1 this
  have hker : ρ0 x.left = 1 := by
    have : (cmp x.left) ∈ (Subtype.val ⁻¹' O1 : Set H0) := hgV1
    rw [hO1e] at this
    simpa using this
  rw [rhoS_apply, hker, hΦn, mul_one]

theorem range_iotaS : H0 ⊔ Subgroup.zpowers φ ≤ (iotaS cmp φ ad hcmp).range := by
  refine sup_le (fun h hh => ⟨SemidirectProduct.inl (cmp.symm ⟨h, hh⟩), ?_⟩) ?_
  · rw [iotaS_apply]; simp
  · rw [Subgroup.zpowers_le]
    exact ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), by rw [iotaS_apply]; simp⟩

/-- Density makes `P ⋊ ℤ → Ar ⧸ V` onto for every open normal `V`. -/
theorem surj_mk (hdense : (H0 ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤)
    (V : Subgroup Ar) [V.Normal] (hV : IsOpen (V : Set Ar)) :
    Function.Surjective ((QuotientGroup.mk' V).comp (iotaS cmp φ ad hcmp)) := by
  have hRV : IsOpen (((iotaS cmp φ ad hcmp).range ⊔ V : Subgroup Ar) : Set Ar) :=
    Subgroup.isOpen_mono le_sup_right hV
  have htop : (iotaS cmp φ ad hcmp).range ⊔ V = ⊤ := by
    rw [eq_top_iff, ← hdense]
    exact Subgroup.topologicalClosure_minimal _ ((range_iotaS cmp φ ad hcmp).trans le_sup_left)
      (Subgroup.isClosed_of_isOpen _ hRV)
  intro y
  induction y using QuotientGroup.induction_on with | H σ => ?_
  have hσ : σ ∈ (((iotaS cmp φ ad hcmp).range ⊔ V : Subgroup Ar) : Set Ar) := by
    rw [htop]; exact Subgroup.mem_top σ
  rw [Subgroup.mul_normal] at hσ
  obtain ⟨a, ⟨x, rfl⟩, v, hv, rfl⟩ := Set.mem_mul.mp hσ
  refine ⟨x, ?_⟩
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  exact QuotientGroup.eq.mpr (by simpa using hv)

include hcmp hΦ in
/-- **Existence** of the continuous extension. -/
theorem exists_ext (hρ0 : IsOpen (ρ0.ker : Set P)) (O : ℕ → Subgroup Ar)
    (hO : ∀ M, 0 < M → IsOpen (O M : Set Ar)) (hgeoO : ∀ M, 0 < M → H0 ≤ O M)
    (hdeg : ∀ M (n : ℤ), 0 < M → φ ^ n ∈ O M → (M : ℤ) ∣ n)
    (hdense : (H0 ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤) :
    ∃ ρ : Ar →* U, IsOpen (ρ.ker : Set Ar) ∧ (∀ g, ρ (cmp g) = ρ0 g) ∧ ρ φ = Φ := by
  obtain ⟨V, hVn, hVo, hV⟩ := exists_V cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg
  have hs := surj_mk cmp φ ad hcmp hdense V hVo
  have hk : ((QuotientGroup.mk' V).comp (iotaS cmp φ ad hcmp)).ker ≤ (rhoS ad ρ0 Φ hΦ).ker :=
    fun x hx => hV x ((QuotientGroup.eq_one_iff _).mp hx)
  set ρb := ((QuotientGroup.mk' V).comp (iotaS cmp φ ad hcmp)).liftOfRightInverse (Function.surjInv hs)
    (Function.rightInverse_surjInv hs) ⟨rhoS ad ρ0 Φ hΦ, hk⟩ with hρb
  have hc : ∀ x, ρb (QuotientGroup.mk' V (iotaS cmp φ ad hcmp x)) = rhoS ad ρ0 Φ hΦ x := fun x =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨rhoS ad ρ0 Φ hΦ, hk⟩ x
  refine ⟨ρb.comp (QuotientGroup.mk' V), ?_, fun g => ?_, ?_⟩
  · refine Subgroup.isOpen_mono (fun v hv => ?_) hVo
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff v).mpr hv, map_one]
  · have := hc (SemidirectProduct.inl g)
    rw [iotaS_apply, rhoS_apply] at this
    simpa using this
  · have := hc (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    rw [iotaS_apply, rhoS_apply] at this
    simpa using this

/-- The extension `ρ : Ar →* U` of `ρ0 ∘ cmp⁻¹` with `ρ φ = Φ`. -/
def extRep (hρ0 : IsOpen (ρ0.ker : Set P)) (O : ℕ → Subgroup Ar)
    (hO : ∀ M, 0 < M → IsOpen (O M : Set Ar)) (hgeoO : ∀ M, 0 < M → H0 ≤ O M)
    (hdeg : ∀ M (n : ℤ), 0 < M → φ ^ n ∈ O M → (M : ℤ) ∣ n)
    (hdense : (H0 ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤) : Ar →* U :=
  Classical.choose (exists_ext cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense)

variable (hρ0 : IsOpen (ρ0.ker : Set P)) (O : ℕ → Subgroup Ar)
  (hO : ∀ M, 0 < M → IsOpen (O M : Set Ar)) (hgeoO : ∀ M, 0 < M → H0 ≤ O M)
  (hdeg : ∀ M (n : ℤ), 0 < M → φ ^ n ∈ O M → (M : ℤ) ∣ n)
  (hdense : (H0 ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤)

theorem isOpen_ker_extRep :
    IsOpen ((extRep cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense).ker : Set Ar) :=
  (Classical.choose_spec (exists_ext cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense)).1

theorem extRep_cmp (g : P) : extRep cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense (cmp g) = ρ0 g :=
  (Classical.choose_spec (exists_ext cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense)).2.1 g

theorem extRep_phi : extRep cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense φ = Φ :=
  (Classical.choose_spec (exists_ext cmp φ ad hcmp ρ0 Φ hΦ hρ0 O hO hgeoO hdeg hdense)).2.2

end Ext

end RamanujanPetersson.EtArithB1.ExtG

end


end


