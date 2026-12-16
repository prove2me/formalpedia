-- Prove2me | Definitions.hex_39.hex_04.Def_RPLib_FX_FibB_001
-- name    : RPLib_FX_FibB_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T16:50:47.181404+00:00
-- url     : https://prove2.me/theorems/3904b433-d91f-553f-bf21-42433d3248be
-- title:
--   A good line in the affine plane, library file 001
-- statement:
--   File 001 of the library for the good line in the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
--   * `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_EtArith_B1_InstA2`: S4-EtArith-B1 (7), PI1-CMP-A2: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], Frac 𝔽_q[X][Y])`
--   * `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
--
--   **Formalization note.** One file of a library formalizing a Bertini-type theorem for the étale fundamental group of the affine plane: for a homomorphism $\rho$ from $\pi_1(\mathbb A^2)$ with open kernel there is a line through the origin whose fundamental group has the same image under $\rho$. `goodLine_main` is the case of an algebraically closed base field, `exists_goodLineData` the case of a finite base field $\mathbb F_q$, where the line is defined over a finite extension of $\mathbb F_q$ and the geometric fundamental groups are compared. `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` is the Galois group of the maximal subextension of an algebraic closure of `K` that is unramified over `A`, and `pi1geo A K p` is its subgroup fixing the elements algebraic over the prime field. The proof is direct: a primitive element of the covering gives a monic polynomial over $K[x, y]$; its restriction to a line of slope $s$ factors over $K[[t]]$, degree bounds for monic factors show that only finitely many slopes are bad, and on a good line the decomposition group is everything. It builds on the fundamental group libraries `RPLib_FX_EtP1_*`, `RPLib_FX_EtArithB1_*` and `RPLib_FX_EtArithB3_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1; J.-P. Jouanolou, Théorèmes de Bertini et applications, Progress in Math. 42 (1983); N. M. Katz, Affine cohomological transforms, perversity, and monodromy, J. Amer. Math. Soc. 6 (1993), 149-222; N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132

import Mathlib
import Definitions.hex_7d.hex_01.Def_RPLib_FX_EtArithB1_012
import Definitions.hex_ab.hex_80.Def_RPLib_FX_EtArithB3_003

/-!
# A good line in the affine plane, library file 001

Declarations of the formalization of a Bertini-type theorem for the étale fundamental group of the affine
plane: for a homomorphism from pi_1(A^2) with open kernel there is a line through the origin whose fundamental
group has the same image (goodLine_main over an algebraically closed field, exists_goodLineData for the
geometric fundamental groups over a finite field): factorization of a primitive polynomial over power series,
degree bounds for monic factors, finiteness of the bad slopes, decomposition groups along the line, and descent
of the line to a finite field, re-hosted declaration by declaration from the library modules below, on top of
the fundamental group libraries RPLib_FX_EtP1_*, RPLib_FX_EtArithB1_* and RPLib_FX_EtArithB3_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_UnrExt`: S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_UnrMax`: S4-Lefschetz L4c+d (part 2b): `K_U` is also the maximal unramified extension of a finite `E ⊆ K_U`
* `S4.Def_RP_Lefschetz_Pi1Sub`: S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_EtArith_B1_InstA2`: S4-EtArith-B1 (7), PI1-CMP-A2: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], Frac 𝔽_q[X][Y])`
* `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_UnrExt =====
section

/-!
# S4-Lefschetz L4d (part 1): `K_U` is unramified over a finite subextension `E ⊆ K_U`

Easy direction of "`K_U` is the maximal unramified extension of `E` too": for `E ≤ M` with `M` unramified finite
Galois over `K`, `M` viewed over `E` (`IntermediateField.extendScalars h`) is unramified finite Galois over `E`
(`unrIn_extendScalars`): `Gal(M/E) → Gal(M/K)` is injective and maps inertia into inertia (`mem_inertia_comap`,
`inertia_eq_bot_of_injective`). Hence every point of `K_U` lies in an `E`-unramified finite Galois subextension
(`exists_unrIn_of_mem`), when `E ⊆ K_U` is finite over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section InertiaHom

variable {G G' B B' : Type} [Group G] [Group G'] [CommRing B] [CommRing B'] [MulSemiringAction G B]
  [MulSemiringAction G' B']

theorem inertia_eq_bot_of_injective (f : B →+* B') (r : G' →* G) (hr : Function.Injective r)
    (hf : ∀ (σ : G') (b : B), f (r σ • b) = σ • f b)
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.inertia G = ⊥) (Q' : Ideal B') (hQ' : Q'.IsPrime) :
    Q'.inertia G' = ⊥ := by
  have hP : (Q'.comap f).IsPrime := Ideal.IsPrime.comap _
  rw [eq_bot_iff]
  intro σ hσ
  have hin := mem_inertia_comap f r hf Q' hσ
  rw [h _ hP, Subgroup.mem_bot] at hin
  rw [Subgroup.mem_bot]
  exact hr (hin.trans r.map_one.symm)

end InertiaHom

section Ext

variable (A : Type) {K Ω : Type} [CommRing A] [Field K] [Algebra A K] [Field Ω] [Algebra K Ω] [Algebra A Ω]
  [IsScalarTower A K Ω]

variable {E M : IntermediateField K Ω} (h : E ≤ M)

/-- `M` and `IntermediateField.extendScalars h` are the same field. -/
def eExt : M ≃ₐ[K] IntermediateField.extendScalars h where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- `Gal(M/E) → Gal(M/K)`. -/
def galExt : (IntermediateField.extendScalars h ≃ₐ[E] IntermediateField.extendScalars h) →* (M ≃ₐ[K] M) where
  toFun σ := (eExt h).trans ((σ.restrictScalars K).trans (eExt h).symm)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem galExt_apply (σ : IntermediateField.extendScalars h ≃ₐ[E] IntermediateField.extendScalars h) (x : M) :
    ((galExt h σ x : M) : Ω) = (σ (eExt h x) : Ω) := rfl

theorem galExt_injective : Function.Injective (galExt h) := by
  intro σ τ hστ
  ext x
  exact congrArg (fun ρ : M ≃ₐ[K] M => ((ρ ((eExt h).symm x) : M) : Ω)) hστ

/-- The integral closures of `A` in `M` and in `IntermediateField.extendScalars h` (same values). -/
def intClExt : integralClosure A M →+* integralClosure A (IntermediateField.extendScalars h) where
  toFun x := ⟨eExt h x, IntermediateField.coe_isIntegral_iff.mp
    (IntermediateField.coe_isIntegral_iff.mpr x.2 : IsIntegral A ((x : M) : Ω))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem unrIn_extendScalars (hM : UnrIn A K Ω M) : UnrIn A E Ω (IntermediateField.extendScalars h) := by
  obtain ⟨hfd, hgal, hun⟩ := hM
  have : FiniteDimensional K (IntermediateField.extendScalars h) := LinearEquiv.finiteDimensional (eExt h).toLinearEquiv
  have : IsGalois K (IntermediateField.extendScalars h) := IsGalois.of_algEquiv (eExt h)
  refine ⟨Module.Finite.of_restrictScalars_finite K E _, IsGalois.tower_top_of_isGalois K E _, ?_⟩
  exact inertia_eq_bot_of_injective (intClExt A h) (galExt h) (galExt_injective h) (fun _ _ => rfl) hun

end Ext

section Mem

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- Every point of `K_U` lies in an `E`-unramified finite Galois subextension, for `E ⊆ K_U` finite over `K`. -/
theorem exists_unrIn_of_mem (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (hE : E ≤ maxUnram A K) (z : AlgebraicClosure K) (hz : z ∈ maxUnram A K) :
    ∃ L : IntermediateField E (AlgebraicClosure K), UnrIn A E (AlgebraicClosure K) L ∧ z ∈ L := by
  classical
  obtain ⟨M₁, hM₁, hz₁⟩ := (mem_maxUnram_iff A K z).1 hz
  let b := Module.finBasis K E
  let t : Finset (AlgebraicClosure K) := Finset.univ.image (fun i => ((b i : E) : AlgebraicClosure K))
  have hs : ∀ x ∈ t, x ∈ maxUnram A K := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hE (b i).2
  obtain ⟨N, hN, hadj⟩ := exists_unramSet_of_finite A K t hs
  have hEN : E ≤ N := by
    intro x hx
    apply hadj
    show ((⟨x, hx⟩ : E) : AlgebraicClosure K) ∈ IntermediateField.adjoin K (t : Set (AlgebraicClosure K))
    rw [← b.sum_repr ⟨x, hx⟩, IntermediateField.coe_sum]
    refine sum_mem (fun i _ => ?_)
    rw [IntermediateField.coe_smul]
    exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin K _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hM := sup_mem_unramSet A K hM₁ hN
  exact ⟨IntermediateField.extendScalars (hEN.trans le_sup_right),
    unrIn_extendScalars A (hEN.trans le_sup_right) hM, (le_sup_left : M₁ ≤ M₁ ⊔ N) hz₁⟩

end Mem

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

/-- L4c+d: for `E ⊆ K_U` finite over `K` and any `ι : Ē ≃ₐ[E] K̄`, `y ∈ maxUnram A E ↔ ι y ∈ maxUnram A K`. -/
theorem mem_maxUnram_iff_of_sub (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (hE : E ≤ maxUnram A K) (ι : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K) (y : AlgebraicClosure E) :
    y ∈ maxUnram A E ↔ ι y ∈ maxUnram A K := by
  rw [mem_maxUnram_iff_of_equiv A E ι y]
  constructor
  · rintro ⟨L, hL, hy⟩
    exact le_maxUnram_of_unrIn A K E hE L hL _ hy
  · intro h
    exact exists_unrIn_of_mem A K E hE _ h

end Max

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Sub =====
section

/-!
# S4-Lefschetz L4e: `π₁` of a finite subextension `E ⊆ K_U` is the subgroup of `π₁(K)` fixing `E`

`ιE : Ē ≃ₐ[E] K̄`; `map_maxUnram`: `ιE` maps `K_U(E)` onto `K_U` (as `E`-field), giving `jE`; `theta`:
`π₁(E) → π₁(K)`, `σ ↦ jE σ jE⁻¹`, injective, continuous, with range the automorphisms fixing `E`; `thetaHomeo`:
`π₁(E) ≃ₜ* Δ` for `Δ` the fixing group of `E`; `exists_sub_of_isOpen`: every open `Δ` is such a fixing group.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover CurveCoh Topology

noncomputable section

section Pi1Sub

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K)

instance isAlgClosure_sub : IsAlgClosure E (AlgebraicClosure K) :=
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) E⟩

/-- A chosen `Ē ≃ₐ[E] K̄`. -/
def ιE : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K :=
  IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure K)

theorem map_maxUnram [FiniteDimensional K E] :
    (maxUnram A E).map (ιE K E : AlgebraicClosure E →ₐ[E] AlgebraicClosure K) =
      IntermediateField.extendScalars hE := by
  ext y
  rw [IntermediateField.mem_map, IntermediateField.mem_extendScalars]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_maxUnram_iff_of_sub A K E hE (ιE K E) x).1 hx
  · intro hy
    refine ⟨(ιE K E).symm y, (mem_maxUnram_iff_of_sub A K E hE (ιE K E) _).2 ?_, ?_⟩
    · rwa [AlgEquiv.apply_symm_apply]
    · exact (ιE K E).apply_symm_apply y

/-- `K_U(E) ≃ₐ[E] K_U`. -/
def jE [FiniteDimensional K E] : maxUnram A E ≃ₐ[E] IntermediateField.extendScalars hE :=
  (IntermediateField.equivMap (maxUnram A E) (ιE K E : AlgebraicClosure E →ₐ[E] AlgebraicClosure K)).trans
    (IntermediateField.equivOfEq (map_maxUnram A K E hE))

end Pi1Sub

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

end Pow

/-! ### `theta` -/

section Theta

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (E : IntermediateField K (AlgebraicClosure K)) (hE : E ≤ maxUnram A K) [FiniteDimensional K E]

/-- `K_U ≃+* K_U(E)`, the identification underlying `theta`. -/
def kE : maxUnram A K ≃+* maxUnram A E :=
  (eExt hE).toRingEquiv.trans (jE A K E hE).symm.toRingEquiv

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

/-- `σ ↦ e σ e⁻¹` for `e = equivOfEq h`. -/
def pi1CongrEquiv (h : maxUnram A K = maxUnram B K) : Pi1 A K ≃* Pi1 B K :=
  (IntermediateField.equivOfEq h).autCongr

/-- Conjugation by `equivOfEq` is continuous (after `subst` it is the identity). -/
theorem autCongr_equivOfEq_continuous {M₁ M₂ : IntermediateField K (AlgebraicClosure K)} (h : M₁ = M₂) :
    Continuous (IntermediateField.equivOfEq h).autCongr := by
  subst h
  rw [IntermediateField.equivOfEq_rfl, AlgEquiv.autCongr_refl]
  exact continuous_id

theorem pi1CongrEquiv_continuous (h : maxUnram A K = maxUnram B K) : Continuous (pi1CongrEquiv h) :=
  autCongr_equivOfEq_continuous h

/-- `π₁(A) ≃ₜ* π₁(B)` when `K_U(A) = K_U(B)`. -/
def pi1Congr (h : maxUnram A K = maxUnram B K) : Pi1 A K ≃ₜ* Pi1 B K :=
  have hc : Continuous (pi1CongrEquiv h) := pi1CongrEquiv_continuous h
  have : T2Space (Pi1 B K) := krullTopology_t2
  { pi1CongrEquiv h with
    continuous_toFun := hc
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := (pi1CongrEquiv h).toEquiv) hc).symm.continuous }

theorem pi1Congr_apply (h : maxUnram A K = maxUnram B K) (σ : Pi1 A K) :
    pi1Congr h σ = pi1CongrEquiv h σ := rfl

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_InstA2 =====
section

/-!
# S4-EtArith-B1 (7), PI1-CMP-A2: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], Frac 𝔽_q[X][Y])`

S4-EtPi1Geo's comparison `cmp` (dimension-free) instantiated at `A' = 𝔽_q[X][Y]`, `AK = k[X][Y]` (`k`
algebraically closed and algebraic over the finite field `𝔽_q`), `F2 = FractionRing 𝔽_q[X][Y]`, `FK` any fraction
field of `k[X][Y]`. The algebras are local (`alg1`, `algPK2`, `algPF2`, `algRF2`, `algKF2`); the field hypotheses
of `cmp` are `hgen_A2`, `hcl_A2`, `isAlgebraic_A2`, `hq_A1`, the ring one `isIntegral_A2` (Mathlib's
`Algebra.IsIntegral R[X] S[X]` twice). Exports **`cmpA2`**, **`iotaA2`**, **`cmpA2_apply`**, the restriction lemma
**`iotaA2_algebraMap`**, `iotaA2_CC` (constants go to `kA2`), `iotaA2_X`, `iotaA2_CX` (the two variables are
fixed), `kA2_isConst`, `kA2_surj`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open Polynomial IntermediateField CurveCoh EtPi1Geo

noncomputable section

section A2

variable (Fq k FK : Type) [Field Fq] [Field k] [Algebra Fq k] [Field FK] [Algebra k[X][X] FK]
  [IsFractionRing k[X][X] FK]

/-- `𝔽_q[X] → k[X]` coefficientwise (local use only). -/
abbrev alg1 : Algebra Fq[X] k[X] := Polynomial.algebra Fq k

/-- `𝔽_q[X][Y] → k[X][Y]` coefficientwise (local use only). -/
abbrev algPK2 : Algebra Fq[X][X] k[X][X] := @Polynomial.algebra Fq[X] k[X] _ _ (alg1 Fq k)

/-- `F2 = Frac 𝔽_q[X][Y]`. -/
abbrev F2 : Type := FractionRing Fq[X][X]

/-- The coefficientwise map `𝔽_q[X][Y] → k[X][Y]`. -/
abbrev mapPK2 : Fq[X][X] →+* k[X][X] := mapRingHom (mapRingHom (algebraMap Fq k))

theorem injective_PF2 : Function.Injective ((algebraMap k[X][X] FK).comp (mapPK2 Fq k)) :=
  (IsFractionRing.injective k[X][X] FK).comp (map_injective _ (map_injective _ (algebraMap Fq k).injective))

/-- `𝔽_q[X][Y] → FK` through `k[X][Y]` (local use only). -/
abbrev algPF2 : Algebra Fq[X][X] FK := ((algebraMap k[X][X] FK).comp (mapPK2 Fq k)).toAlgebra

/-- `F2 → FK` (local use only). -/
abbrev algRF2 : Algebra (F2 Fq) FK :=
  (IsFractionRing.lift (K := F2 Fq) (injective_PF2 Fq k FK)).toAlgebra

/-- `k → FK` (local use only). -/
abbrev algKF2 : Algebra k FK := ((algebraMap k[X][X] FK).comp (C.comp C)).toAlgebra

theorem algRF2_alg (a : Fq[X][X]) : letI := algRF2 Fq k FK
    algebraMap (F2 Fq) FK (algebraMap Fq[X][X] (F2 Fq) a) = algebraMap k[X][X] FK (mapPK2 Fq k a) := by
  letI := algRF2 Fq k FK
  exact IsFractionRing.lift_algebraMap _ a

theorem tower_PRF2 : letI := algRF2 Fq k FK; letI := algPF2 Fq k FK; IsScalarTower Fq[X][X] (F2 Fq) FK := by
  letI := algRF2 Fq k FK; letI := algPF2 Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap (K := F2 Fq) (injective_PF2 Fq k FK) a).symm

omit [IsFractionRing k[X][X] FK] in
theorem tower_PKF2 : letI := algPK2 Fq k; letI := algPF2 Fq k FK; IsScalarTower Fq[X][X] k[X][X] FK := by
  letI := algPK2 Fq k; letI := algPF2 Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algRF2_X : letI := algRF2 Fq k FK
    algebraMap (F2 Fq) FK (algebraMap Fq[X][X] (F2 Fq) X) = algebraMap k[X][X] FK X := by
  rw [algRF2_alg, coe_mapRingHom, map_X]

theorem algRF2_CX : letI := algRF2 Fq k FK
    algebraMap (F2 Fq) FK (algebraMap Fq[X][X] (F2 Fq) (C X)) = algebraMap k[X][X] FK (C X) := by
  rw [algRF2_alg, coe_mapRingHom, map_C, coe_mapRingHom, map_X]

/-- `FK = F2(k)`. -/
theorem mem_adjoin_A2 (y : FK) : letI := algRF2 Fq k FK; letI := algKF2 k FK
    y ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
  letI := algRF2 Fq k FK; letI := algKF2 k FK
  have hX : algebraMap k[X][X] FK X ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
    rw [← algRF2_X Fq k FK]
    exact IntermediateField.algebraMap_mem _ _
  have hCX : algebraMap k[X][X] FK (C X) ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
    rw [← algRF2_CX Fq k FK]
    exact IntermediateField.algebraMap_mem _ _
  have hk : ∀ c : k, algebraMap k[X][X] FK (C (C c)) ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) :=
    fun c => subset_adjoin _ _ ⟨c, rfl⟩
  have hpoly1 : ∀ g : k[X], algebraMap k[X][X] FK (C g) ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
    intro g
    rw [g.as_sum_range_C_mul_X_pow, map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul, map_pow, map_mul, map_pow]
    exact mul_mem (hk _) (pow_mem hCX _)
  have hpoly : ∀ f : k[X][X], algebraMap k[X][X] FK f ∈ adjoin (F2 Fq) (Set.range (algebraMap k FK)) := by
    intro f
    rw [f.as_sum_range_C_mul_X_pow, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul, map_pow]
    exact mul_mem (hpoly1 _) (pow_mem hX _)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k[X][X]) y
  exact div_mem (hpoly a) (hpoly b)

variable (p : ℕ) [Fact p.Prime] [Finite Fq] [CharP Fq p]

omit [Fact p.Prime] [Finite Fq] in
theorem charP_F2 : CharP (F2 Fq) p :=
  charP_of_injective_ringHom (f := (algebraMap Fq[X][X] (F2 Fq)).comp ((C : Fq[X] →+* Fq[X][X]).comp C))
    ((IsFractionRing.injective Fq[X][X] (F2 Fq)).comp (C_injective.comp C_injective)) p

omit [Fact p.Prime] in
theorem hgen_A2 [Algebra.IsAlgebraic Fq k] : letI := algRF2 Fq k FK
    ∀ c : FK, c ∈ adjoin (F2 Fq) {x : FK | IsConst p x} := by
  letI := algRF2 Fq k FK; letI := algKF2 k FK
  exact hgen_of p (F2 Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A2 Fq k FK)

include p in
theorem isAlgebraic_A2 [Algebra.IsAlgebraic Fq k] : letI := algRF2 Fq k FK
    Algebra.IsAlgebraic (F2 Fq) FK := by
  letI := algRF2 Fq k FK; letI := algKF2 k FK
  exact isAlgebraic_of p (F2 Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A2 Fq k FK)

omit [IsFractionRing k[X][X] FK] [Fact p.Prime] [Finite Fq] [CharP Fq p] in
theorem isIntegral_A2 [Algebra.IsAlgebraic Fq k] : letI := algPK2 Fq k; Algebra.IsIntegral Fq[X][X] k[X][X] := by
  letI := alg1 Fq k; letI := algPK2 Fq k
  infer_instance

omit [IsFractionRing k[X][X] FK] in
theorem hcl_A2 [IsAlgClosed k] :
    ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x :=
  letI := algKF2 k FK
  hcl_of_isAlgClosed p FK k

end A2

section CmpA2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X][X] FK] [IsFractionRing k[X][X] FK]

/-- **PI1-CMP for `A²`**: `π₁(k[X][Y], FK) ≃ₜ* π₁^geo(𝔽_q[X][Y], F2)`, conjugation by `iotaA2`. -/
def cmpA2 : Pi1 k[X][X] FK ≃ₜ* pi1geo Fq[X][X] (F2 Fq) (Fintype.card Fq) :=
  letI := alg1 Fq k; letI := algPK2 Fq k; letI := algPF2 Fq k FK; letI := algRF2 Fq k FK
  haveI := tower_PRF2 Fq k FK; haveI := tower_PKF2 Fq k FK
  haveI := charP_F2 Fq p; haveI := isAlgebraic_A2 Fq k FK p; haveI := isIntegral_A2 Fq k
  cmp p Fq[X][X] (F2 Fq) FK k[X][X] (Fintype.card Fq) (hgen_A2 Fq k FK p) (hq_A1 Fq p) (hcl_A2 k FK p)

/-- **The field identification for `A²`**: `maxUnram k[X][Y] FK ≃+* maxUnram 𝔽_q[X][Y] F2`. -/
def iotaA2 : maxUnram k[X][X] FK ≃+* maxUnram Fq[X][X] (F2 Fq) :=
  letI := alg1 Fq k; letI := algPK2 Fq k; letI := algPF2 Fq k FK; letI := algRF2 Fq k FK
  haveI := tower_PRF2 Fq k FK; haveI := tower_PKF2 Fq k FK
  haveI := charP_F2 Fq p; haveI := isAlgebraic_A2 Fq k FK p; haveI := isIntegral_A2 Fq k
  (iota p Fq[X][X] (F2 Fq) FK k[X][X] (hgen_A2 Fq k FK p)).toRingEquiv

/-- **`cmpA2_apply`**: `cmpA2 g = ι ∘ g ∘ ι⁻¹`. -/
theorem cmpA2_apply (σ : Pi1 k[X][X] FK) (x : maxUnram Fq[X][X] (F2 Fq)) :
    (cmpA2 p Fq k FK σ : Pi1 Fq[X][X] (F2 Fq)) x = iotaA2 p Fq k FK (σ ((iotaA2 p Fq k FK).symm x)) := by
  letI := alg1 Fq k; letI := algPK2 Fq k; letI := algPF2 Fq k FK; letI := algRF2 Fq k FK
  haveI := tower_PRF2 Fq k FK; haveI := tower_PKF2 Fq k FK
  haveI := charP_F2 Fq p; haveI := isAlgebraic_A2 Fq k FK p; haveI := isIntegral_A2 Fq k
  exact cmp_apply p Fq[X][X] (F2 Fq) FK k[X][X] (Fintype.card Fq) (hgen_A2 Fq k FK p) (hq_A1 Fq p)
    (hcl_A2 k FK p) σ x

/-- The `F2`-embedding `FK → F̄2` (`phiFK`). -/
def phiA2 : FK →+* AlgebraicClosure (F2 Fq) :=
  letI := algRF2 Fq k FK
  haveI := isAlgebraic_A2 Fq k FK p
  (phiFK (F2 Fq) FK).toRingHom

omit [IsAlgClosed k] in
/-- **Restriction lemma**: `ι` is `phiA2` on `FK`. -/
theorem iotaA2_algebraMap (c : FK) :
    (iotaA2 p Fq k FK (algebraMap FK (maxUnram k[X][X] FK) c) : AlgebraicClosure (F2 Fq)) = phiA2 p Fq k FK c := by
  letI := alg1 Fq k; letI := algPK2 Fq k; letI := algPF2 Fq k FK; letI := algRF2 Fq k FK
  haveI := tower_PRF2 Fq k FK; haveI := tower_PKF2 Fq k FK
  haveI := charP_F2 Fq p; haveI := isAlgebraic_A2 Fq k FK p; haveI := isIntegral_A2 Fq k
  exact iota_algebraMap p Fq[X][X] (F2 Fq) FK k[X][X] (hgen_A2 Fq k FK p) c

end CmpA2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_FibBound_B_Dec =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group

* **`stabilizer_eq_top_of_irreducible`** (general; `S/R` finite flat with Galois group `G`, `Q` maximal over
  maximal `p`): if `θ ∈ S` is a root mod `Q` of `F̄ = F mod p`, `F̄` irreducible and `|G| ≤ deg F`, then
  `Stab(Q) = G` (`|Stab| = e·f ≥ f ≥ deg F̄ ≥ |G|`).
* **`stabilizer_eq_top_S`**: the instance for `S = integralClosure Rp L0` (SepL setting), with `θ` from
  `integralClosure A L0` and `F ∈ A[T]`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson.EtArithB3
open scoped Pointwise

section General

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
  [Module.Finite R S] [Module.Flat R S] (G : Type) [Group G] [Finite G] [MulSemiringAction G S]
  [IsGaloisGroup G R S]

attribute [local instance] Ideal.Quotient.field in
/-- **Full decomposition group from an irreducible residue polynomial.** -/
theorem stabilizer_eq_top_of_irreducible [FaithfulSMul R S] (p : Ideal R) [p.IsMaximal] (Q : Ideal S)
    [Q.IsMaximal] [Q.LiesOver p] (F : R[X]) (hF : F.Monic) (hdeg : Nat.card G ≤ F.natDegree) (θ : S)
    (hθ : aeval (Ideal.Quotient.mk Q θ) (F.map (Ideal.Quotient.mk p)) = 0)
    (hirr : Irreducible (F.map (Ideal.Quotient.mk p))) : MulAction.stabilizer G Q = ⊤ := by
  classical
  have hf : Module.finrank (R ⧸ p) (S ⧸ Q) = p.inertiaDegIn S := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg p Q G, Ideal.inertiaDeg_eq_of_isMaximal p Q]
  have hmin : F.map (Ideal.Quotient.mk p) = minpoly (R ⧸ p) (Ideal.Quotient.mk Q θ) :=
    minpoly.eq_of_irreducible_of_monic hirr hθ (hF.map _)
  have hn : F.natDegree ≤ Module.finrank (R ⧸ p) (S ⧸ Q) := by
    rw [← hF.natDegree_map (Ideal.Quotient.mk p), hmin]
    exact minpoly.natDegree_le _
  have he : p.ramificationIdxIn S ≠ 0 := Ideal.ramificationIdxIn_ne_zero G
  have hcard : Nat.card G ≤ Nat.card (MulAction.stabilizer G Q) := by
    rw [card_stabilizer_eq_mul G p Q, ← hf]
    exact hdeg.trans (hn.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)))
  exact Subgroup.eq_top_of_card_eq _ (le_antisymm (Subgroup.card_le_card_group _) hcard)

end General

/-! Shortcut instances: elaborating `MulAction.stabilizer (L0 ≃ₐ[K] L0) Q` for
`Q : Ideal (integralClosure Rp L0)` can time out in typeclass search; the four instances below give the
search a direct path and are defeq to the ones it would find. -/
section Shortcut

end Shortcut

section Instance

end Instance

end RamanujanPetersson.FibBoundB

end

end


