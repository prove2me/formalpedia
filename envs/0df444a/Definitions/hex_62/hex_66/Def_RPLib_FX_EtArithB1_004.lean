-- Prove2me | Definitions.hex_62.hex_66.Def_RPLib_FX_EtArithB1_004
-- name    : RPLib_FX_EtArithB1_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:49:35.894845+00:00
-- url     : https://prove2.me/theorems/62660da2-86fc-504d-9b44-c6a2f2fab57e
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 004
-- statement:
--   File 004 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
--   * `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
--   * `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
--   * `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
--   * `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
--   * `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
--   * `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtArith_B1_ExtG`: S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)
--   * `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
--   * `S4.Def_RP_Lefschetz_PtCount`: S4-Lefschetz, L5b: counting Frobenius-fixed points of an intermediate cover
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_d7.hex_74.Def_RPLib_FX_EtArithB1_001
import Definitions.hex_fb.hex_1d.Def_RPLib_FX_EtArithB1_002

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 004

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_ResPt`: S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_Lefschetz_UnrTower`: S4-Lefschetz L4c (part 1): `K_U` depends only on the integral closure
* `S4.Def_RP_EtArith_B1_PrTw`: S4-EtArith-B1 (8) FrobW, step F2b-3: transport of primes along a semilinear field isomorphism
* `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
* `S4.Def_RP_EtArith_B1_GalConj`: S4-EtArith-B1, PI1-SIGMA (ii) part 1: conjugation by a semilinear automorphism, `Gal(η) → π₁` side
* `S4.Def_RP_EtArith_B1_GenTw`: S4-EtArith-B1 (8) FrobW, step F2b-2: the generic lift under a semilinear base twist
* `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
* `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtArith_B1_ExtG`: S4-EtArith-B1 (8) ExtG: extending a geometric representation by a Frobenius (abstract)
* `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
* `S4.Def_RP_Lefschetz_PtCount`: S4-Lefschetz, L5b: counting Frobenius-fixed points of an intermediate cover
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_ResPt =====
section

/-!
# S4-EtCompact, O9c (b2) step C2b: the geometric point over a closed point of `Spec A`

`X = Spec R`, `t : X`, `Ω_t = κ(t)^sep` (the field of `geomPtAt t`).
* `chi t : R ⟶ Ω_t`, the ring map of `geomPtAt t`; `chi_eq`: it is `R → κ(t) → Ω_t`.
* For `A` of finite type over `k = k̄` and `t` closed: `base_bijective` (`k → κ(t)` is bijective),
  `isAlgClosed_residue`, **`isAlgClosed_Om`** (`Ω_t` is algebraically closed) and **`chi_surjective`**.
* Fibre points of `geomPtAt t` over an etale `V` with `e : V ⟶ Spec B`: `psi t e a : B ⟶ Ω_t`,
  `psi_comp` (on the structure map it is `chi t`), `psiAlg` (an `R`-algebra map for the structure `chi t`),
  `fiber_ext_psi` (`e` mono: fibre points are determined by `psi`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

section Gen

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

/-- `chi t = R → κ(t) → Ω_t`. -/
theorem chi_eq : chi t = rho t ≫ CommRingCat.ofHom (algebraMap
    ((Spec (CommRingCat.of R)).residueField t) (Om t)) := by
  have h1 : Spec.map (rho t) = (Spec (CommRingCat.of R)).fromSpecResidueField t := Spec.map_preimage _
  apply Spec.map_injective
  refine (Spec.map_preimage _).trans ?_
  refine Eq.trans ?_ (Spec.map_comp _ _).symm
  first
    | exact (pt_eq t).trans (congrArg (fun f => Spec.map (CommRingCat.ofHom (algebraMap
        ((Spec (CommRingCat.of R)).residueField t) (Om t))) ≫ f) h1.symm)
    | (rw [h1]; exact pt_eq t)

end Gen

section Closed

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

include k ht in
/-- **`chi t : A → Ω_t` is onto** at a closed point. -/
theorem chi_surjective : Function.Surjective (chi t).hom := by
  have := isAlgClosed_residue k A t ht
  intro z
  obtain ⟨c, rfl⟩ := sepClosure_surjective _ z
  obtain ⟨a, rfl⟩ := (base_bijective k A t ht).2 c
  refine ⟨algebraMap k A a, ?_⟩
  rw [chi_eq]
  rfl

end Closed

end RamanujanPetersson.EtCompact.ResPt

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

/-- `psiAlg` on a standard chart (the chart map is the identity). -/
def psiS (P : StandardEtalePair R) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) :
    @AlgHom R P.Ring (Om t) _ _ _ _ (chi t).hom.toAlgebra :=
  psiAlg t (B' := P.Ring) (V := specE R P.Ring) (𝟙 _) (Category.id_comp _) a'

end Chart

section Lift

end Lift

section Sp

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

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

/-- The integral closures of `S` and of `R` in `L` are the same subring. -/
def intClEquiv (L : IntermediateField K (AlgebraicClosure K)) :
    integralClosure S L ≃+* integralClosure R L where
  toFun x := ⟨x.1, (isIntegral_iff_tower R S K L x.1).1 x.2⟩
  invFun x := ⟨x.1, (isIntegral_iff_tower R S K L x.1).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem intClEquiv_val (L : IntermediateField K (AlgebraicClosure K)) (x : integralClosure S L) :
    ((intClEquiv R S K L x : L)) = (x : L) := rfl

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

end RamanujanPetersson.EtArithB1

end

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

theorem galAct_smulComm : letI := galAct A K Ω
    SMulCommClass Gal(Ω/K) A (integralClosure A Ω) := by
  letI := galAct A K Ω
  refine ⟨fun g a b => Subtype.ext ?_⟩
  rw [galAct_coe, Subalgebra.coe_smul, Subalgebra.coe_smul, galAct_coe, Algebra.smul_def, Algebra.smul_def,
    map_mul, IsScalarTower.algebraMap_apply A K Ω a, AlgEquiv.commutes]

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

/-- `Ω` over `K_U` through `genEmb ∘ s` (local use only). -/
abbrev algS : Algebra (maxUnram A K) (SeparableClosure (genField A)) := ((genEmb A K).comp s.toRingHom).toAlgebra

end Gen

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

theorem psiS_of_left (t : Spec (CommRingCat.of R)) (P : StandardEtalePair R)
    (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) (φ : P.Ring →+* Om t)
    (h : ((geomPtAt t).liftOf a').left = Spec.map (CommRingCat.ofHom φ)) (c : P.Ring) : psiS t P a' c = φ c := by
  have h' : psi t (V := specE R P.Ring) (B := CommRingCat.of P.Ring) (𝟙 (Spec (CommRingCat.of P.Ring))) a' =
      CommRingCat.ofHom φ := by
    apply Spec.map_injective
    exact (Spec.map_preimage _).trans ((Category.comp_id _).trans h)
  exact congrArg (fun f => f.hom c) h'

section Main

end Main

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_Lefschetz_UnrFix =====
section

/-!
# S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"

* `conj_mem_inertia`: inertia is stable under conjugation (translate the prime by the conjugating element).
* `mem_fixingSubgroup_iSup`: an automorphism fixes a compositum iff it fixes every piece.
* `exists_unramSet_ge`: a finite `E ⊆ K_U` lies in one unramified finite Galois `N`.
* `fix_of_unram`, `fix_of_unrIn`: an automorphism of `K̄` whose restriction to `M` is inertial fixes every unramified
  Galois `L ⊆ M` over `K`, and (if it fixes `E`) every unramified Galois `L' ⊆ M` over `E`.
* `le_sepCl_of_unrIn`: a Galois extension `L'` of `E ⊆ N` is separable over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Conj

end Conj

section Fix

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- Same over `E`: if `ρ` also fixes `E`, it fixes every `E`-unramified Galois `L' ⊆ M`. -/
theorem fix_of_unrIn {E M : IntermediateField K (AlgebraicClosure K)} (L' : IntermediateField E (AlgebraicClosure K))
    (hL' : UnrIn A E (AlgebraicClosure K) L') (hLM : ∀ x ∈ L', x ∈ M) [Normal K M]
    (Q : Ideal (integralClosure A M)) [Q.IsPrime] (ρ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hρE : ∀ x ∈ E, ρ x = x)
    (hρ : AlgEquiv.restrictNormalHom M ρ ∈ Q.inertia (M ≃ₐ[K] M)) : ∀ x ∈ L', ρ x = x := by
  obtain ⟨-, hgal, hun⟩ := hL'
  let ρE : AlgebraicClosure K ≃ₐ[E] AlgebraicClosure K :=
    { ρ.toRingEquiv with commutes' := fun e => hρE e e.2 }
  let fE : integralClosure A L' →+* integralClosure A M :=
    { toFun := fun y => ⟨⟨((y : L') : AlgebraicClosure K), hLM _ (y : L').2⟩,
        IntermediateField.coe_isIntegral_iff.mp
          (IntermediateField.coe_isIntegral_iff.mpr y.2 : IsIntegral A ((y : L') : AlgebraicClosure K))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hP : (Q.comap fE).IsPrime := Ideal.IsPrime.comap _
  have hin : AlgEquiv.restrictNormalHom L' ρE ∈ (Q.comap fE).inertia (L' ≃ₐ[E] L') := by
    intro y
    show fE (AlgEquiv.restrictNormalHom L' ρE • y - y) ∈ Q
    have h : AlgEquiv.restrictNormalHom M ρ • fE y - fE y ∈ Q := hρ (fE y)
    convert h using 2
    apply Subtype.ext; apply Subtype.ext
    show ((AlgEquiv.restrictNormalHom L' ρE (y : L') : L') : AlgebraicClosure K) - ((y : L') : AlgebraicClosure K)
      = ((AlgEquiv.restrictNormalHom M ρ (fE y : M) : M) : AlgebraicClosure K) - ((y : L') : AlgebraicClosure K)
    rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
    rfl
  rw [hun _ hP, Subgroup.mem_bot] at hin
  intro x hx
  have h1 := AlgEquiv.restrictNormalHom_apply L' ρE ⟨x, hx⟩
  rw [hin] at h1
  exact h1.symm

end Fix

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrMax =====
section

/-!
# S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`

* `unram_normalClosure`: the normal closure `M` of `P` is unramified as soon as every automorphism of `K̄` with
  inertial restriction to `M` fixes `P` (conjugates of an inertia element are inertial at translated primes).
* `le_maxUnram_of_unrIn` (D2): for `E ⊆ K_U` finite over `K`, every finite Galois `L'/E` unramified over `A` lies in
  `K_U` (take `N ⊇ E` in `unramSet`, `M` = normal closure of `L' ⊔ N`).
* `mem_maxUnram_iff_of_sub`: `y ∈ maxUnram A E ↔ ι y ∈ maxUnram A K` for any `ι : Ē ≃ₐ[E] K̄` (D1 + D2).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Max

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- The normal closure of `P` is unramified if every automorphism with inertial restriction fixes `P`. -/
theorem unram_normalClosure (P : IntermediateField K (AlgebraicClosure K))
    (hkey : ∀ (Q : Ideal (integralClosure A (IntermediateField.normalClosure K P (AlgebraicClosure K)))), Q.IsPrime →
      ∀ ρ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      AlgEquiv.restrictNormalHom (IntermediateField.normalClosure K P (AlgebraicClosure K)) ρ ∈
        Q.inertia (IntermediateField.normalClosure K P (AlgebraicClosure K) ≃ₐ[K] IntermediateField.normalClosure K P (AlgebraicClosure K)) →
      ∀ x ∈ P, ρ x = x) :
    IsUnramifiedSub A K (IntermediateField.normalClosure K P (AlgebraicClosure K)) := by
  intro Q hQ
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  obtain ⟨σ, hσ⟩ : ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ∀ y : ↥(IntermediateField.normalClosure K P (AlgebraicClosure K)),
      σ (y : AlgebraicClosure K) = ((τ y : IntermediateField.normalClosure K P (AlgebraicClosure K)) : AlgebraicClosure K) :=
    ⟨τ.liftNormal (AlgebraicClosure K), fun y => τ.liftNormal_commutes (AlgebraicClosure K) y⟩
  have hrσ : AlgEquiv.restrictNormalHom (IntermediateField.normalClosure K P (AlgebraicClosure K)) σ = τ := by
    ext y
    rw [AlgEquiv.restrictNormalHom_apply, hσ]
  have key : ∀ φ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ x ∈ P, (φ⁻¹ * σ * φ) x = x := by
    intro φ
    refine hkey (Q.comap (MulSemiringAction.toRingHom _ _
      (AlgEquiv.restrictNormalHom (IntermediateField.normalClosure K P (AlgebraicClosure K)) φ))) (Ideal.IsPrime.comap _) _ ?_
    rw [map_mul, map_mul, map_inv, hrσ]
    exact conj_mem_inertia _ Q hτ
  have hfixM : σ ∈ (IntermediateField.normalClosure K P (AlgebraicClosure K)).fixingSubgroup := by
    rw [IntermediateField.normalClosure_def'', mem_fixingSubgroup_iSup]
    intro φ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hx
    have h2 : φ ((φ⁻¹ * σ * φ) y) = φ y := congrArg φ (key φ y hy)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h2
    exact (AlgEquiv.apply_symm_apply φ _).symm.trans h2
  ext y
  rw [AlgEquiv.one_apply, ← hσ]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hfixM y y.2

end Max

end

end Lefschetz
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

/-- The identification `F̄ ≃ F̄K`, `FK`-linear for `phiFK`. -/
def iotaK : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure FK :=
  letI := algFK F FK
  haveI := towerFK F FK
  haveI : IsAlgClosure FK (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) FK⟩
  (IsAlgClosure.equiv FK (AlgebraicClosure F) (AlgebraicClosure FK)).restrictScalars F

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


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

/-- `P ⋊ ℤ → Ar`, `(g, n) ↦ cmp g · φ^n`. -/
def iotaS : P ⋊[act ad] Multiplicative ℤ →* Ar :=
  SemidirectProduct.lift (H0.subtype.comp cmp.toMulEquiv.toMonoidHom) (zpowersHom Ar φ) fun n =>
    MonoidHom.ext fun g => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, zpowersHom_apply, MulAut.conj_apply]
      exact map_zpow_conj ad (H0.subtype.comp cmp.toMulEquiv.toMonoidHom) φ hcmp _ g

theorem iotaS_apply (x : P ⋊[act ad] Multiplicative ℤ) :
    iotaS cmp φ ad hcmp x = (cmp x.left : Ar) * φ ^ (Multiplicative.toAdd x.right) := rfl

end Ext

end RamanujanPetersson.EtArithB1.ExtG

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

/-- Restriction of `σ ∈ π₁` to `SM M`. -/
def resSM (M : ℕ) (σ : Pi1 A K) : SM A K Fq M →ₐ[Fq] SM A K Fq M where
  toFun y := ⟨σ y, (mem_SM A K Fq M _).2 (by rw [← map_pow, (mem_SM A K Fq M y).1 y.2])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by
    show σ (algebraMap Fq (maxUnram A K) c) = algebraMap Fq (maxUnram A K) c
    exact (σ.toAlgHom.restrictScalars Fq).commutes c)

end RamanujanPetersson.EtArithB1.ExtF

end


end

-- ===== S4.Def_RP_Lefschetz_PtCount =====
section

/-!
# S4-Lefschetz, L5b: counting Frobenius-fixed points of an intermediate cover

`B / A` with a finite group `G` (`A = B^G`, unramified), a subgroup `H`, an intermediate ring `C` with `C = B^H`,
an algebraically closed field `Ω` with an endomorphism `Fr`, a point `u : A → Ω` and a lift `w0 : B → Ω` of `u` with
`Fr ∘ w0 = w0 ∘ F` (`F ∈ G`). Then (`card_fixed_ptRes`)

  `#{x ∈ G | x⁻¹ F x ∈ H} = #{v : C → Ω over u | Fr ∘ v = v} * |H|`,

via the restrictions `ptRes C w0 x : c ↦ w0 (x • c)` (fibers = left cosets `x H`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

section PtCountGen

end PtCountGen

section PtCount

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {G : Type} [Group G] [MulSemiringAction G B]
  {Ω : Type} [Field Ω]

/-- Two translates of a ring hom `w : B → Ω` agree only for equal group elements (unramified action). -/
theorem pt_smul_eq (hun : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (w : B →+* Ω) {g₁ g₂ : G}
    (h : ∀ b, w (g₁ • b) = w (g₂ • b)) : g₁ = g₂ := by
  have h1 : g₂⁻¹ * g₁ = 1 := by
    refine hom_smul_free hun (w.comp (MulSemiringAction.toRingHom G B g₂)) fun b => ?_
    show w (g₂ • (g₂⁻¹ * g₁) • b) = w (g₂ • b)
    rw [← mul_smul, mul_inv_cancel_left]
    exact h b
  exact (inv_mul_eq_one.1 h1).symm

end PtCount

end

end Lefschetz
end RamanujanPetersson


end


