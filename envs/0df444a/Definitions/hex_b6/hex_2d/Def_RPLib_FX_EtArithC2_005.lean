-- Prove2me | Definitions.hex_b6.hex_2d.Def_RPLib_FX_EtArithC2_005
-- name    : RPLib_FX_EtArithC2_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T21:17:33.577583+00:00
-- url     : https://prove2.me/theorems/b62d158c-f157-51f1-b447-0213e85c60c7
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 005
-- statement:
--   File 005 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
--   * `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
--   * `S4.Def_RP_EtArith_B1_SpConj`: S4-EtArith-B1 (8) FrobW, step F2a: specialization morphisms for conjugate primes
--   * `S4.Def_RP_EtArith_C2_FrobCg`: S4-EtArith-C2 T3c: Frobenius elements at points under `pi1Congr`
--   * `S4.Def_RP_Lefschetz_LefO`: S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)
--   * `S4.Def_RP_EtArith_C2_Lev`: S4-EtArith-C2 T2: the pi1-model trace formula at one coefficient level
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_00.hex_d2.Def_RPLib_FX_Lisse2D_083

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 005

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

* `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
* `S4.Def_RP_Lefschetz_PtCov`: S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points
* `S4.Def_RP_EtArith_B1_SpConj`: S4-EtArith-B1 (8) FrobW, step F2a: specialization morphisms for conjugate primes
* `S4.Def_RP_EtArith_C2_FrobCg`: S4-EtArith-C2 T3c: Frobenius elements at points under `pi1Congr`
* `S4.Def_RP_Lefschetz_LefO`: S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)
* `S4.Def_RP_EtArith_C2_Lev`: S4-EtArith-C2 T2: the pi1-model trace formula at one coefficient level
-/

set_option autoImplicit false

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

-- ===== S4.Def_RP_Lefschetz_PtCov =====
section

/-!
# S4-Lefschetz, L5c3: one finite level for all blocks, normalized Frobenius elements at points

* `exists_unramSet_fix`: a finite unramified Galois level `L` containing a finite set of `K_U`, whose fixer in
  `π₁(U)` lies in a given open subgroup; `fix_of_resPt_eq_one`, `pi_eq_of_resPt_eq`, `piBar` (`π` through
  `Gal(L/K)`), `piBar_resPt`.
* `isConj_of_isFrobPt`: two Frobenius elements at the same point are conjugate modulo an open normal subgroup.
* `kStar hq n`: the constants `x ∈ K_U` with `x ^ (q ^ n) = x` (a finite field with an `Fq`-algebra structure),
  `incStar` into the pro-chart.
* `exists_normFrob`: at every point `u` (with `Fr ∘ u = u`, finite image) there are a point `w` of the pro-chart over
  `u` and a Frobenius element `F` (`w ∘ F = Fr ∘ w`) with `w = ιS` on `kStar` (normalization by `φ ^ j`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open GalCover CurveCoh

section PtCovLevel

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K}

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- **Frobenius classes are well defined**: two Frobenius elements at the same point are conjugate modulo an open
subgroup `ker π`. -/
theorem isConj_of_isFrobPt {Gf : Type} [Group Gf] (π : Pi1 A K →* Gf) (hπ : IsOpen (π.ker : Set (Pi1 A K)))
    {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : A →+* Ω) (hfin : (Set.range u).Finite) {F F' : Pi1 A K}
    (hF : IsFrobPt A K Fr u F) (hF' : IsFrobPt A K Fr u F') : IsConj (π F) (π F') := by
  classical
  obtain ⟨L, hL, -, hfix⟩ := exists_unramSet_fix A K π.ker hπ ∅ (fun x hx => by simp at hx)
  have hLU : L ≤ maxUnram A K := le_maxUnram_of_mem hL
  haveI := hL.1
  haveI := hL.2.1
  haveI : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := A) K L
  haveI : IsGaloisGroup (L ≃ₐ[K] L) A (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) A (integralClosure A L) K L
  haveI : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A K L (integralClosure A L)
  have hker : ∀ σ : Pi1 A K, resPt A K hLU σ = 1 → π σ = 1 := fun σ hσ =>
    MonoidHom.mem_ker.1 (hfix σ (fix_of_resPt_eq_one hLU hσ))
  obtain ⟨w, hw, hwF⟩ := hF
  obtain ⟨w', hw', hwF'⟩ := hF'
  have hA : ∀ v : proChart A K A →+* Ω, v.comp (algebraMap A _) = u →
      (v.comp (jPt A K hLU)).comp (algebraMap A (integralClosure A L)) = u := fun v hv => RingHom.ext fun a => by
    show v (jPt A K hLU (algebraMap A _ a)) = u a
    rw [jPt_algebraMap]
    exact RingHom.congr_fun hv a
  haveI : Finite (integralClosure A L ⧸ RingHom.ker (w'.comp (jPt A K hLU))) :=
    finite_quot_ker _ (by rw [hA w' hw']; exact hfin)
  obtain ⟨g, hg⟩ := hom_smul_trans (A := A) (G := L ≃ₐ[K] L) (w.comp (jPt A K hLU)) (w'.comp (jPt A K hLU))
    ((hA w hw).trans (hA w' hw').symm)
  have hfr : ∀ (v : proChart A K A →+* Ω) (σ : Pi1 A K), (∀ b, v (σ • b) = Fr (v b)) →
      ∀ b, (v.comp (jPt A K hLU)) (resPt A K hLU σ • b) = Fr ((v.comp (jPt A K hLU)) b) := fun v σ hv b => by
    show v (jPt A K hLU (resPt A K hLU σ • b)) = Fr (v (jPt A K hLU b))
    rw [jPt_smul, hv]
  have heq : g * resPt A K hLU F' = resPt A K hLU F * g := by
    refine pt_smul_eq (G := L ≃ₐ[K] L) hL.2.2 (w.comp (jPt A K hLU)) fun b => ?_
    rw [mul_smul, mul_smul, ← hg, hfr w' F' hwF' b, hfr w F hwF, hg]
  obtain ⟨x, rfl⟩ := resPt_surjective A K hLU g
  have h2 : resPt A K hLU F' = resPt A K hLU (x⁻¹ * F * x) := by
    rw [map_mul, map_mul, map_inv, mul_assoc, ← heq, inv_mul_cancel_left]
  rw [isConj_iff]
  refine ⟨(π x)⁻¹, ?_⟩
  rw [inv_inv, pi_eq_of_resPt_eq hLU π hker h2, map_mul, map_mul, map_inv]

end PtCovLevel

section KStar

end KStar

end

end Lefschetz
end RamanujanPetersson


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

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (𝔓 : Ideal (integralClosure R Ω)) [𝔓.IsPrime]
  [IsAlgClosed (Om t)] (hκ : Function.Surjective (chi t).hom)
  (hker : RingHom.ker (chi t).hom = 𝔓.comap (algebraMap R (integralClosure R Ω)))
  (𝔓' : Ideal (integralClosure R Ω)) [𝔓'.IsPrime]
  (hker' : RingHom.ker (chi t).hom = 𝔓'.comap (algebraMap R (integralClosure R Ω)))
  (σ : Ω ≃ₐ[R] Ω) (hσ : ∀ b, b ∈ 𝔓 ↔ galB σ b ∈ 𝔓')

include hσ in
theorem gl_conj (P : StandardEtalePair R) (a' : (geomPtAt t).point.fiber.obj (specE R P.Ring)) :
    (σ : Ω →ₐ[R] Ω).comp (gl t 𝔓 hκ hker P a') = gl t 𝔓' hκ hker' P a' := by
  letI := (chi t).hom.toAlgebra
  exact genLift_conj 𝔓 P hκ hker 𝔓' hker' σ hσ (psiS t P a')

include hσ in
theorem genL_conj (W : (Spec (CommRingCat.of R)).Etale) (a : (geomPtAt t).point.fiber.obj W) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ genL t 𝔓 hκ hker W a = genL t 𝔓' hκ hker' W a := by
  obtain ⟨P, g, a', h⟩ := exists_std t W a
  have h2 : CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom ≫ CommRingCat.ofHom (σ : Ω →+* Ω) =
      CommRingCat.ofHom (gl t 𝔓' hκ hker' P a').toRingHom := by
    ext x
    exact DFunLike.congr_fun (gl_conj t 𝔓 hκ hker 𝔓' hker' σ hσ P a') x
  have h3 : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
      Spec.map (CommRingCat.ofHom (gl t 𝔓 hκ hker P a').toRingHom) =
      Spec.map (CommRingCat.ofHom (gl t 𝔓' hκ hker' P a').toRingHom) :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map h2)
  rw [genL_eq t 𝔓 hκ hker W a P g a' h, genL_eq t 𝔓' hκ hker' W a P g a' h]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) h3)

end Lift

section Sp

end Sp

end RamanujanPetersson.EtArithB1

end

end

-- ===== S4.Def_RP_EtArith_C2_FrobCg =====
section

/-!
# S4-EtArith-C2 T3c: Frobenius elements at points under `pi1Congr`

For `S` integral over `R` with the same maximal unramified extension (`h : maxUnram R K = maxUnram S K`, e.g.
`R = 𝔽_q[X]`, `S = Rfin 𝔽_q (RatFunc 𝔽_q)`, `h = EtPi1Geo.hU`), a Frobenius element `F` at a point `u : S → Ω`
transports to the Frobenius element `(pi1Congr h).symm F` at `u ∘ (R → S)`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtArithC2

noncomputable section

open IntermediateField CurveCoh GalCover Lefschetz

variable (R S K : Type) [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra R K] [Algebra S K]
  [IsScalarTower R S K] [Algebra.IsIntegral R S] (h : maxUnram R K = maxUnram S K)

/-- The pro-chart of `R` maps to the pro-chart of `S` along `equivOfEq h`. -/
def proChartMap : proChart R K R →+* proChart S K S where
  toFun x := ⟨IntermediateField.equivOfEq h x.1, (isIntegral_iff_tower R S K (maxUnram S K) _).2
    (IsIntegral.map (((IntermediateField.equivOfEq h).toAlgHom).restrictScalars R) x.2)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem proChartMap_val (x : proChart R K R) :
    ((proChartMap R S K h x : maxUnram S K) : AlgebraicClosure K) = (x.1 : AlgebraicClosure K) := by
  show ((IntermediateField.equivOfEq h x.1 : maxUnram S K) : AlgebraicClosure K) = _
  exact congrArg Subtype.val (IntermediateField.equivOfEq_apply h x.1)

/-- **T3c.** Frobenius elements at points transport along `pi1Congr`. -/
theorem isFrobPt_congr {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : S →+* Ω) (F : Pi1 S K)
    (hF : IsFrobPt S K Fr u F) : IsFrobPt R K Fr (u.comp (algebraMap R S)) ((pi1Congr h).symm F) := by
  obtain ⟨w, hw1, hw2⟩ := hF
  have hR : ∀ r : R, proChartMap R S K h (algebraMap R (proChart R K R) r) =
      algebraMap S (proChart S K S) (algebraMap R S r) := fun r => by
    apply Subtype.ext
    apply Subtype.ext
    rw [proChartMap_val]
    show algebraMap R (AlgebraicClosure K) r = algebraMap S (AlgebraicClosure K) (algebraMap R S r)
    rw [IsScalarTower.algebraMap_apply R K (AlgebraicClosure K), IsScalarTower.algebraMap_apply S K
      (AlgebraicClosure K), ← IsScalarTower.algebraMap_apply R S K]
  have hm : ∀ b, proChartMap R S K h ((pi1Congr h).symm F • b) = F • proChartMap R S K h b := fun b => by
    have h2 := pi1Congr_val h ((pi1Congr h).symm F) b.1 (proChartMap R S K h b).1 (proChartMap_val R S K h b).symm
    rw [ContinuousMulEquiv.apply_symm_apply] at h2
    apply Subtype.ext
    apply Subtype.ext
    rw [proChartMap_val]
    exact h2.symm
  refine ⟨w.comp (proChartMap R S K h), ?_, fun b => ?_⟩
  · ext r
    rw [← hw1]
    simp only [RingHom.comp_apply, hR]
  · simp only [RingHom.comp_apply, hm, hw2]

end

end EtArithC2
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_LefO =====
section

/-!
# S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)

`Λ` is a finite local ring, free of finite rank over `ℤ/l^n`, whose maximal ideal is principal, `(ϖ)` with `ϖ` of exact
nilpotency index `a` (for `O` a DVR finite free over `ℤ_l`: `Λ = O/l^n`, `a = e n`).
* `charP_residue_of_cast`: the residue field of a local ring killed by `l^N` has characteristic `l`;
* `cone_free_O`: the cone terms `K¹(M)`, `K²(M)` are free and finite over `Λ` for free finite `M`;
* **`lefschetz_main_O`**: `Tr(F^m | M) - Tr(F^m | K¹(M)) + Tr(F^m | K²(M)) = Σ_{u ∈ U(𝔽_{q^m})} Tr(τ(π F_u)⁻¹ | M)`
  over `Λ`: the Lefschetz numbers over `Λ` are those over `ℤ/l^n` (`lefschetz_frob_pow_bc`), i.e. point counts
  (`lefschetz_count_main`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue

theorem charP_residue_of_cast {R : Type} [CommRing R] [IsLocalRing R] {l N : ℕ} [Fact l.Prime]
    (h : ((l ^ N : ℕ) : R) = 0) : CharP (IsLocalRing.ResidueField R) l := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime), ← map_natCast (IsLocalRing.residue R) l,
    IsLocalRing.residue_eq_zero_iff]
  refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
  have h2 : IsUnit ((l ^ N : ℕ) : R) := by rw [Nat.cast_pow]; exact hu.pow N
  rw [h] at h2
  exact not_isUnit_zero h2

section O

end O

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_C2_Lev =====
section

/-!
# S4-EtArith-C2 T2: the pi1-model trace formula at one coefficient level

For a single continuous representation `ρ` of `Pi1 (Rfin Fq K) K` on a finite free module over a finite local ring
`Λ` with principal maximal ideal that is free over some `ℤ/l^N` (e.g. `O/l^n` for `O = O_λ`): for every sufficiently
divisible auxiliary degree `rr`, every valid point sum `Σ_{u ∈ U(𝔽_{q^m})} Tr(ρ(F_u)⁻¹ | M)` equals the alternating
trace of the geometric Frobenius `φ⁻¹ ^ m` on the cone complex (`K⁰ = M`, `K¹`, `K²`), i.e.
`Σ_i (-1)^i Tr(frob^m | curveH^i_c(ρ))` at the level of the perfect complex (no freeness of `H^i_c` needed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace EtArithC2

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Lefschetz

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

/-- `x` is the point sum `Σ_{u ∈ U(𝔽_{q^m})} Tr(ρ(F_u)⁻¹ | M)` for some valid point data of auxiliary degree `rr`. -/
def IsPtSum {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 (Rfin Fq K) K) M) (m rr : ℕ) (x : Λ) : Prop :=
  ∃ (hQ : 1 < p ^ (e * rr)) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (Fr : Ω →+* Ω)
    (_ : ∀ z, Fr z = z ^ (Fintype.card Fq ^ m)) (ιS : kStar (Rfin Fq K) K hq rr →+* Ω)
    (S : Finset (Rfin Fq K →+* Ω)) (Fu : (Rfin Fq K →+* Ω) → Pi1 (Rfin Fq K) K),
    (∀ u, u ∈ S ↔ (u.comp (algebraMap Fq (Rfin Fq K)) = ιS.comp (algebraMap Fq (kStar (Rfin Fq K) K hq rr)) ∧
      Fr.comp u = u)) ∧
    (∀ u ∈ S, ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* Ω,
      w.comp (algebraMap (Rfin Fq K) _) = u ∧ (∀ b, w (Fu u • b) = Fr (w b)) ∧
        ∀ y, w (incStar (Rfin Fq K) K hq rr hQ y) = ιS y) ∧
    x = ∑ u ∈ S, LinearMap.trace Λ M (ρ (Fu u)⁻¹)

end

end EtArithC2
end RamanujanPetersson


end


