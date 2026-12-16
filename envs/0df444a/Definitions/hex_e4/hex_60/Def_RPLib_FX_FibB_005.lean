-- Prove2me | Definitions.hex_e4.hex_60.Def_RPLib_FX_FibB_005
-- name    : RPLib_FX_FibB_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T17:06:28.395609+00:00
-- url     : https://prove2.me/theorems/e46086ed-5b5f-525a-90bf-a0f24cbe28f2
-- title:
--   A good line in the affine plane, library file 005
-- statement:
--   File 005 of the library for the good line in the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FibBound_B_Mv`: S4-FibBound-B, step Mv: from `A2 K = MvPolynomial (Fin 2) K` to `𝔽_q[X][X]`
--   * `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
--   * `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
--   * `S4.Def_RP_FibBound_B_Prim`: S4-FibBound-B, step Prim: good generic data from a finite unramified Galois cover of `A²`
--   * `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
--   * `S4.Def_RP_FibBound_B_Bad1`: S4-FibBound-B, step Bad1: specialising the generic roots, and properness of generic partial products
--   * `S4.Def_RP_FibBound_B_Bad2`: S4-FibBound-B, step Bad2: finitely many bad slopes
--   * `S4.Def_RP_FibBound_B_Fin`: S4-FibBound-B, step Fin: a good slope defined over a finite field
--   * `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
--
--   **Formalization note.** One file of a library formalizing a Bertini-type theorem for the étale fundamental group of the affine plane: for a homomorphism $\rho$ from $\pi_1(\mathbb A^2)$ with open kernel there is a line through the origin whose fundamental group has the same image under $\rho$. `goodLine_main` is the case of an algebraically closed base field, `exists_goodLineData` the case of a finite base field $\mathbb F_q$, where the line is defined over a finite extension of $\mathbb F_q$ and the geometric fundamental groups are compared. `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` is the Galois group of the maximal subextension of an algebraic closure of `K` that is unramified over `A`, and `pi1geo A K p` is its subgroup fixing the elements algebraic over the prime field. The proof is direct: a primitive element of the covering gives a monic polynomial over $K[x, y]$; its restriction to a line of slope $s$ factors over $K[[t]]$, degree bounds for monic factors show that only finitely many slopes are bad, and on a good line the decomposition group is everything. It builds on the fundamental group libraries `RPLib_FX_EtP1_*`, `RPLib_FX_EtArithB1_*` and `RPLib_FX_EtArithB3_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1; J.-P. Jouanolou, Théorèmes de Bertini et applications, Progress in Math. 42 (1983); N. M. Katz, Affine cohomological transforms, perversity, and monodromy, J. Amer. Math. Soc. 6 (1993), 149-222; N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132

import Mathlib
import Definitions.hex_39.hex_04.Def_RPLib_FX_FibB_001
import Definitions.hex_33.hex_9a.Def_RPLib_FX_FibB_002
import Definitions.hex_4b.hex_2e.Def_RPLib_FX_FibB_003

/-!
# A good line in the affine plane, library file 005

Declarations of the formalization of a Bertini-type theorem for the étale fundamental group of the affine
plane: for a homomorphism from pi_1(A^2) with open kernel there is a line through the origin whose fundamental
group has the same image (goodLine_main over an algebraically closed field, exists_goodLineData for the
geometric fundamental groups over a finite field): factorization of a primitive polynomial over power series,
degree bounds for monic factors, finiteness of the bad slopes, decomposition groups along the line, and descent
of the line to a finite field, re-hosted declaration by declaration from the library modules below, on top of
the fundamental group libraries RPLib_FX_EtP1_*, RPLib_FX_EtArithB1_* and RPLib_FX_EtArithB3_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FibBound_B_Mv`: S4-FibBound-B, step Mv: from `A2 K = MvPolynomial (Fin 2) K` to `𝔽_q[X][X]`
* `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
* `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
* `S4.Def_RP_FibBound_B_Prim`: S4-FibBound-B, step Prim: good generic data from a finite unramified Galois cover of `A²`
* `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
* `S4.Def_RP_FibBound_B_Bad1`: S4-FibBound-B, step Bad1: specialising the generic roots, and properness of generic partial products
* `S4.Def_RP_FibBound_B_Bad2`: S4-FibBound-B, step Bad2: finitely many bad slopes
* `S4.Def_RP_FibBound_B_Fin`: S4-FibBound-B, step Fin: a good slope defined over a finite field
* `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
-/

set_option autoImplicit false

-- ===== S4.Def_RP_FibBound_B_Mv =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Mv: from `A2 K = MvPolynomial (Fin 2) K` to `𝔽_q[X][X]`

* `polyMv : K[X][X] ≃+* A2 K` (inner variable to `X₀`, outer variable to `X₁`); `algPolyFK2` makes
  `FK2 K = Frac (A2 K)` a fraction field of `K[X][X]`; `maxUnram_mv`: the two models have the same `K_U`;
* for `K` algebraically closed and algebraic over the finite field `𝔽_q`: `iotaMv : K_U(A2 K) ≃ K_U(𝔽_q[X][X])`
  (B1's `iotaA2`), `jMv : 𝔽_q[X][X] → A2 K`, `iotaMv_symm_alg`;
* **`geoC : π₁(A2 K) ≃ₜ* π₁^geo(𝔽_q[X][X])`**, conjugation by `iotaMv` (`geoC_apply`).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB1 EtPi1Geo

section GenInst

end GenInst

scoped instance (priority := high) algMU_F2 (Fq : Type) [Field Fq] : Algebra Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) :=
  algMUgen Fq[X][X] (F2 Fq)

section Model

end Model

section Cmp

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field K] [IsAlgClosed K]
  [Algebra Fq K] [Algebra.IsAlgebraic Fq K]

/-- `𝔽_q[X][X] → A2 K`. -/
def jMv : Fq[X][X] →+* A2 K := (polyMv K).toRingHom.comp (mapPK2 Fq K)

theorem jMv_CC (c : Fq) : jMv Fq K (C (C c)) = MvPolynomial.C (algebraMap Fq K c) := by
  show polyMvHom K (mapRingHom (mapRingHom (algebraMap Fq K)) (C (C c))) = _
  rw [coe_mapRingHom, map_C, coe_mapRingHom, map_C, polyMvHom_CC]

theorem jMv_CX : jMv Fq K (C X) = MvPolynomial.X 0 := by
  show polyMvHom K (mapRingHom (mapRingHom (algebraMap Fq K)) (C X)) = _
  rw [coe_mapRingHom, map_C, coe_mapRingHom, map_X, polyMvHom_CX]

theorem jMv_X : jMv Fq K X = MvPolynomial.X 1 := by
  show polyMvHom K (mapRingHom (mapRingHom (algebraMap Fq K)) X) = _
  rw [coe_mapRingHom, map_X, polyMvHom_X]

/-- `K_U(A2 K) ≃ K_U(𝔽_q[X][X])`. -/
def iotaMv : maxUnram (A2 K) (FK2 K) ≃+* maxUnram Fq[X][X] (F2 Fq) :=
  letI := algPolyFK2 K
  haveI := isFractionRing_poly K
  (IntermediateField.equivOfEq (maxUnram_mv K)).toRingEquiv.trans (iotaA2 p Fq K (FK2 K))

/-- **`π₁(A2 K) ≃ₜ* π₁^geo(𝔽_q[X][X])`.** -/
def geoC : Pi1 (A2 K) (FK2 K) ≃ₜ* pi1geo Fq[X][X] (F2 Fq) (Fintype.card Fq) :=
  letI := algPolyFK2 K
  haveI := isFractionRing_poly K
  (pi1Congr (maxUnram_mv K)).trans (cmpA2 p Fq K (FK2 K))

/-- `geoC δ = ι ∘ δ ∘ ι⁻¹`. -/
theorem geoC_apply (δ : Pi1 (A2 K) (FK2 K)) (x : maxUnram Fq[X][X] (F2 Fq)) :
    (geoC p Fq K δ : Pi1 Fq[X][X] (F2 Fq)) x = iotaMv p Fq K (δ ((iotaMv p Fq K).symm x)) := by
  let := algPolyFK2 K
  have := isFractionRing_poly K
  exact cmpA2_apply p Fq K (FK2 K) (pi1Congr (maxUnram_mv K) δ) x

/-- `iotaA2⁻¹` on `𝔽_q[X][X]` (as B3's `iotaA2_symm_alg`, with shallow imports). -/
theorem iotaA2_symm_base (FK : Type) [Field FK] [Algebra K[X][X] FK] [IsFractionRing K[X][X] FK] (a : Fq[X][X]) :
    (iotaA2 p Fq K FK).symm (algebraMap Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) a) =
      algebraMap FK (maxUnram K[X][X] FK) (algebraMap K[X][X] FK (mapPK2 Fq K a)) := by
  rw [RingEquiv.symm_apply_eq, algMUgen_apply]
  apply Subtype.ext
  rw [iotaA2_algebraMap]
  let := algRF2 Fq K FK
  have := isAlgebraic_A2 Fq K FK p
  rw [← algRF2_alg Fq K FK a]
  exact ((phiFK (F2 Fq) FK).commutes _).symm

/-- `ι⁻¹` on `𝔽_q[X][X]` is `jMv`. -/
theorem iotaMv_symm_alg (a : Fq[X][X]) :
    (iotaMv p Fq K).symm (algebraMap Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) a) =
      algebraMap (A2 K) (maxUnram (A2 K) (FK2 K)) (jMv Fq K a) := by
  let := algPolyFK2 K
  have := isFractionRing_poly K
  have h := iotaA2_symm_base p Fq K (FK2 K) a
  have h1 : (iotaMv p Fq K).symm (algebraMap Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) a) =
      (IntermediateField.equivOfEq (maxUnram_mv K)).symm
        ((iotaA2 p Fq K (FK2 K)).symm (algebraMap Fq[X][X] (maxUnram Fq[X][X] (F2 Fq)) a)) := rfl
  rw [h1, h]
  rfl

end Cmp

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_LineA =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step LineA: the slope line over a finite field

`𝔽_q ⊂ k' ⊂ K`, `k'` finite, `K` algebraically closed and algebraic over `𝔽_q`, `s ∈ k'`.
* `lineAr Fq k' s : 𝔽_q[X][X] → k'[t]`, inner variable to `s·t`, outer variable to `t`; `slopeHom_jMv`: over `K` it is
  `slopeHom K s`;
* `isIntegral_iotaA1`: `iotaA1` sends `K[t]` to elements integral over `k'[t]`;
* **`wLine`**: a pull point `wg` of the line over `K` gives one over `k'` (`isPullPt_wLine`), by `transW` along `iotaMv`
  and `iotaA1`;
* **`iStar_wLine`**: on `π₁(𝔸¹_K) ≃ π₁^geo(𝔸¹_{k'})` (`cmpA1`) the map `i_*` of `wLine` is `geoC ∘ i_*` of `wg`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB1 EtArithB3 EtPi1Geo

section LineAr

end LineAr

section Over

variable (p : ℕ) [Fact p.Prime] (Fq k' K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k'] [Fintype k']
  [CharP k' p] [Field K] [IsAlgClosed K] [Algebra Fq k'] [Algebra Fq K] [Algebra k' K] [IsScalarTower Fq k' K]
  [Algebra.IsAlgebraic Fq K] [Algebra.IsAlgebraic k' K]

/-- Over `K`, `lineAr s` is `slopeHom K s`. -/
theorem slopeHom_jMv (s : k') (a : Fq[X][X]) :
    slopeHom K (algebraMap k' K s) (jMv Fq K a) = (lineAr Fq k' s a).map (algebraMap k' K) := by
  have h : (slopeHom K (algebraMap k' K s)).comp (jMv Fq K) =
      (mapRingHom (algebraMap k' K)).comp (lineAr Fq k' s) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun c => ?_) ?_) ?_
    · simp only [RingHom.comp_apply]
      rw [jMv_CC, lineAr_CC, slopeHom_C, coe_mapRingHom, map_C, ← IsScalarTower.algebraMap_apply]
    · simp only [RingHom.comp_apply]
      rw [jMv_CX, lineAr_CX, slopeHom_X0, coe_mapRingHom, Polynomial.map_mul, map_C, map_X]
    · simp only [RingHom.comp_apply]
      rw [jMv_X, lineAr_X, slopeHom_X1, coe_mapRingHom, map_X]
  exact RingHom.congr_fun h a

/-- **The pull point over `k'`** obtained from a pull point `wg` over `K`. -/
def wLine (wg : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X]) :
    proChart Fq[X][X] (F2 Fq) Fq[X][X] →+* proChart k'[X] (RatFunc k') k'[X] :=
  transW wg (iotaMv p Fq K) (jMv Fq K) (iotaMv_symm_alg p Fq K) (iotaA1 p k' K (RatFunc K))
    (isIntegral_iotaA1 p k' K)

variable (s : k') [Algebra (A2 K) K[X]] (h1 : algebraMap (A2 K) K[X] = slopeHom K (algebraMap k' K s))
  [Algebra Fq[X][X] k'[X]] (h2 : algebraMap Fq[X][X] k'[X] = lineAr Fq k' s)
  (wg : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X]) (hwg : IsPullPt wg)

include h1 h2 hwg in
theorem isPullPt_wLine : IsPullPt (wLine p Fq k' K wg) :=
  isPullPt_transW wg hwg _ _ _ _ _ fun a => by
    rw [h1, h2, slopeHom_jMv, iotaA1_base]

/-- **`i_*` of the line over `k'` on the geometric part.** -/
theorem iStar_wLine (hw : IsPullPt (wLine p Fq k' K wg)) (σ : Pi1 K[X] (RatFunc K)) :
    iStar (wLine p Fq k' K wg) hw (cmpA1 p k' K (RatFunc K) σ : Pi1 k'[X] (RatFunc k')) =
      (geoC p Fq K (iStar wg hwg σ) : Pi1 Fq[X][X] (F2 Fq)) := by
  refine iStar_transW wg hwg _ _ _ _ _ hw σ _ _ ⟨fun y => ?_, fun x => ?_⟩
  · rw [cmpA1_apply, RingEquiv.symm_apply_apply]
  · rw [geoC_apply, RingEquiv.symm_apply_apply]

end Over

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Hen =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`

* `O1Stmt` (**OPEN O1**): `K[s]⟦b⟧` is `(b)`-adically complete, for any coefficient ring.
* `exists_roots`: Hensel's lemma (Mathlib `HenselianRing`) for a monic `F ∈ R⟦b⟧[T]` whose reduction
  mod `b` is `∏ (T - c_j)` with `c_i - c_j` units: roots `r_i` with constant terms `c_i`.
* `GoodGen K n`: the data of a good generic polynomial (monic, degree `n`, `NoPMF` over `Frac(A2 K)`, split
  with distinct roots over the origin).
* `genRoot`: the `n` roots of `Qhat P = Qs P ∈ K[s]⟦b⟧[T]`, with constant terms `C (c i)`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {K : Type} [Field K] {n : ℕ}

/-- The `n` generic roots of `Qhat G.P` in `K[s]⟦b⟧`, with constant terms `C (c i)`. -/
theorem exists_genRoot (h1 : O1Stmt) (G : GoodGen K n) :
    ∃ r : Fin n → PowerSeries K[X], (∀ i, (Qhat G.P).IsRoot (r i)) ∧
      ∀ i, PowerSeries.constantCoeff (r i) = C (G.c i) :=
  exists_roots h1 (Qhat G.P) (Qhat_monic G.monic) (fun j => C (G.c j))
    (fun i j hij => by
      rw [← map_sub, Polynomial.isUnit_C]
      exact (sub_ne_zero.2 fun h => hij (G.c_inj h)).isUnit)
    (Qhat_map_constantCoeff G)

/-- The chosen generic roots. -/
def genRoot (h1 : O1Stmt) (G : GoodGen K n) : Fin n → PowerSeries K[X] := (exists_genRoot h1 G).choose

theorem genRoot_isRoot (h1 : O1Stmt) (G : GoodGen K n) (i : Fin n) : (Qhat G.P).IsRoot (genRoot h1 G i) :=
  (exists_genRoot h1 G).choose_spec.1 i

theorem constantCoeff_genRoot (h1 : O1Stmt) (G : GoodGen K n) (i : Fin n) :
    PowerSeries.constantCoeff (genRoot h1 G i) = C (G.c i) :=
  (exists_genRoot h1 G).choose_spec.2 i

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Prim =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Prim: good generic data from a finite unramified Galois cover of `A²`

`O5Stmt K` (`K` algebraically closed; proved in Def_RP_FibBound_B_O5c.lean): for `M/Frac(A2 K)` finite Galois and unramified over
`A2 K`, there are `GoodGen K [M : FK2 K]` data and `θ ∈ integralClosure (A2 K) M` with `P(θ) = 0`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover

/-- **O5** (proved in Def_RP_FibBound_B_O5c.lean, `o5_holds`): good generic data for a finite unramified Galois cover of `A²_K`, `K = K̄`. -/
def O5Stmt (K : Type) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K))) [FiniteDimensional (FK2 K) M]
    [IsGalois (FK2 K) M], IsUnramifiedSub (A2 K) (FK2 K) M →
    ∃ (G : GoodGen K (Module.finrank (FK2 K) M)) (θ : integralClosure (A2 K) M), aeval θ G.P = 0
  -- from Def_RP_GalCover.lean (`IsUnramifiedSub`)

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O5a =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs

`K` is a field, `M / FK2 K` an intermediate field of the algebraic closure, `S := integralClosure (A2 K) M`.
* `m0 K = ker (eval at 0)`, the origin of `A²`, maximal (`m0_isMaximal`); `exists_max_over_m0` (going up);
* `ιM : K → S ⧸ 𝔐` (constants), injective for maximal `𝔐`;
* for `𝔐` over `m0`: `mk_algebraMap_eq_const` (`a ≡ a(0)` modulo `𝔐`), `ιM_comp`;
* **`res_eq_const`** (`K = K̄`): every residue class of `S ⧸ 𝔐` is a constant (`S` integral over `A2 K`; the
  reduction mod `m0` of a monic equation splits over `K`; Def_RP_EtArith_B3_Act.lean `mem_range_of_splits`).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover

variable (K : Type) [Field K] (M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K)))

-- `A2` from Def_RP_FibBound_B_Slope.lean, `FK2` from Def_RP_FibBound_B_Gen.lean

  -- from Mathlib RingTheory.Ideal.Maps (`RingHom.ker_isMaximal_of_surjective (f) (hf)`),
  -- Mathlib Algebra.MvPolynomial.Eval (`MvPolynomial.eval_C : ∀ a, eval f (C a) = a`)

  -- as in Def_RP_EtArith_B3_SepL.lean (`algebraMap_S_injective`)

  -- from Mathlib RingTheory.Ideal.GoingUp (`Ideal.exists_ideal_over_maximal_of_isIntegral`);
  -- `Algebra.IsIntegral (A2 K) (integralClosure (A2 K) M)` is Mathlib's `integralClosure.AlgebraIsIntegral`

variable (𝔐 : Ideal (integralClosure (A2 K) M))

theorem ιM_injective [h : 𝔐.IsMaximal] : Function.Injective (ιM K M 𝔐) := by
  have : Nontrivial (integralClosure (A2 K) M ⧸ 𝔐) := Ideal.Quotient.nontrivial_iff.2 h.ne_top
  exact (ιM K M 𝔐).injective

  -- from Mathlib RingTheory.Ideal.Quotient.Defs (`Ideal.Quotient.eq : mk I x = mk I y ↔ x - y ∈ I`)

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Bad1 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Bad1: specialising the generic roots, and properness of generic partial products

* `evalPS s0 : K[s]⟦b⟧ → K⟦b⟧` (`s ↦ s0` coefficientwise), `Qhat_map_evalPS`;
* the specialised roots `specRoot` of `(Qs0 P s0).map coe` are injective, with constant terms `c i`;
* `gcoef r S k j ∈ K[s]`: the `b^j`-coefficient of the `T^k`-coefficient of `∏_{i ∈ S} (T - r_i)`, and
  `coeff_specRS` (specialisation evaluates `gcoef` at `s0`);
* **`genProper`**: for `0 < #S < n`, some `gcoef S k j` with `j > D` is nonzero (otherwise the partial product
  descends to a proper monic factor of `Qs P`, contradicting `noPMF_Qs`).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {K : Type} [Field K] {n : ℕ}

/-- The specialised roots. -/
def specRoot (h1 : O1Stmt) (G : GoodGen K n) (s0 : K) (i : Fin n) : PowerSeries K := evalPS s0 (genRoot h1 G i)

theorem specRoot_isRoot (h1 : O1Stmt) (G : GoodGen K n) (s0 : K) (i : Fin n) :
    ((Qs0 G.P s0).map (coeR K)).IsRoot (specRoot h1 G s0 i) := by
  rw [← Qhat_map_evalPS]
  exact (genRoot_isRoot h1 G i).map

theorem constantCoeff_specRoot (h1 : O1Stmt) (G : GoodGen K n) (s0 : K) (i : Fin n) :
    PowerSeries.constantCoeff (specRoot h1 G s0 i) = G.c i := by
  rw [specRoot, constantCoeff_evalPS, constantCoeff_genRoot, eval_C]

theorem specRoot_injective (h1 : O1Stmt) (G : GoodGen K n) (s0 : K) : Function.Injective (specRoot h1 G s0) :=
  fun i j h => G.c_inj (by rw [← constantCoeff_specRoot h1 G s0 i, h, constantCoeff_specRoot])

theorem coeff_specRS (h1 : O1Stmt) (G : GoodGen K n) (s0 : K) (S : Finset (Fin n)) (k j : ℕ) :
    PowerSeries.coeff (R := K) j ((RS (specRoot h1 G s0) S).coeff k)
      = (gcoef (genRoot h1 G) S k j).eval s0 := by
  rw [show specRoot h1 G s0 = fun i => evalPS s0 (genRoot h1 G i) from rfl,
    ← RS_map (evalPS s0) (genRoot h1 G) S, coeff_map, coeff_evalPS, gcoef]

theorem Qhat_eq_RS (h1 : O1Stmt) (G : GoodGen K n) : Qhat G.P = RS (genRoot h1 G) Finset.univ :=
  eq_prod_of_roots (Qhat_monic G.monic) ((natDegree_Qhat G.monic).trans G.natDegree_eq)
    (fun i j h => G.c_inj (by
      have h' : PowerSeries.constantCoeff (genRoot h1 G i) = PowerSeries.constantCoeff (genRoot h1 G j) := by
        rw [h]
      rw [constantCoeff_genRoot, constantCoeff_genRoot] at h'
      exact C_injective h'))
    (genRoot_isRoot h1 G)

/-- **Generic partial products are not polynomials of bounded degree.** -/
theorem genProper (h1 : O1Stmt) (G : GoodGen K n) (D : ℕ) (S : Finset (Fin n)) (hS0 : 0 < S.card)
    (hSn : S.card < n) : ∃ kj : ℕ × ℕ, D < kj.2 ∧ gcoef (genRoot h1 G) S kj.1 kj.2 ≠ 0 := by
  by_contra hcon
  have hv : ∀ k j, D < j → PowerSeries.coeff (R := K[X]) j ((RS (genRoot h1 G) S).coeff k) = 0 := by
    intro k j hj
    by_contra hne
    exact hcon ⟨(k, j), hj, hne⟩
  obtain ⟨Gq, hmap, hm⟩ := exists_lift_monic (RS_monic _ S) hv
  have hdvd : Gq ∣ Qs G.P := by
    refine dvd_of_map_dvd (coeR K[X]) (coeR_injective K[X]) hm ?_
    rw [hmap, ← Qhat, Qhat_eq_RS h1 G]
    exact RS_dvd_univ _ S
  have hdeg : Gq.natDegree = S.card := by
    rw [← hm.natDegree_map (coeR K[X]), hmap, natDegree_RS]
  rcases noPMF_Qs G.monic G.noPMF Gq hm hdvd with h | h
  · omega
  · rw [natDegree_Qs G.monic, G.natDegree_eq] at h
    omega

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Bad2 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Bad2: finitely many bad slopes

`BadSlope P = {s0 | ¬ NoPMF (Qs0 P s0)}`. A proper monic factor of `Qs0 P s0` is a specialised partial product
`∏_{i ∈ S} (T - specRoot i)` (step Roots) whose coefficients have `b`-degree `≤ eBound P · n` (O2), so `s0` is a
root of the nonzero `badPoly S = gcoef S k j` (`j > eBound P · n`, from `genProper`). **`finite_badSlopes`.**
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {K : Type} [Field K] {n : ℕ}

theorem badSlope_sub (h1 : O1Stmt) (h2 : O2Stmt) (G : GoodGen K n) {s0 : K} (hs : s0 ∈ BadSlope G.P) :
    ∃ S : Finset (Fin n), 0 < S.card ∧ S.card < n ∧
      ∀ k j, eBound G.P * n < j → (gcoef (genRoot h1 G) S k j).eval s0 = 0 := by
  have hs' : ¬ NoPMF (Qs0 G.P s0) := hs
  simp only [NoPMF, not_forall, not_or] at hs'
  obtain ⟨Gp, hGm, hGF, h0, hnd⟩ := hs'
  have hQm := Qs0_monic G.monic s0
  have hQd : (Qs0 G.P s0).natDegree = n := (natDegree_Qs0 G.monic s0).trans G.natDegree_eq
  obtain ⟨S, hS, hSd⟩ := eq_prod_of_dvd (hQm.map (coeR K)) ((hQm.natDegree_map _).trans hQd)
    (specRoot_injective h1 G s0) (specRoot_isRoot h1 G s0) (hGm.map (coeR K)) (Polynomial.map_dvd _ hGF)
  rw [hGm.natDegree_map] at hSd
  have hle : Gp.natDegree ≤ (Qs0 G.P s0).natDegree := natDegree_le_of_dvd hGF hQm.ne_zero
  refine ⟨S, by omega, by omega, fun k j hj => ?_⟩
  rw [← coeff_specRS, RS, ← hS, coeff_map, coeR, coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hj)
  have hb := h2 K (eBound G.P) (Qs0 G.P s0) Gp hQm hGm hGF (natDegree_coeff_Qs0_le G.P s0) k
  rwa [hQd] at hb

/-- A nonzero polynomial in the slope vanishing at the bad slopes coming from `S`. -/
def badPoly (h1 : O1Stmt) (G : GoodGen K n) (S : Finset (Fin n)) : K[X] :=
  if h : 0 < S.card ∧ S.card < n then
    gcoef (genRoot h1 G) S (genProper h1 G (eBound G.P * n) S h.1 h.2).choose.1
      (genProper h1 G (eBound G.P * n) S h.1 h.2).choose.2
  else 1

theorem badPoly_ne_zero (h1 : O1Stmt) (G : GoodGen K n) (S : Finset (Fin n)) : badPoly h1 G S ≠ 0 := by
  rw [badPoly]
  split_ifs with h
  · exact (genProper h1 G (eBound G.P * n) S h.1 h.2).choose_spec.2
  · exact one_ne_zero

/-- **Finitely many bad slopes.** -/
theorem finite_badSlopes (h1 : O1Stmt) (h2 : O2Stmt) (G : GoodGen K n) : (BadSlope G.P).Finite := by
  refine (Set.finite_iUnion fun S : Finset (Fin n) =>
    Polynomial.finite_setOfPred_isRoot (badPoly_ne_zero h1 G S)).subset ?_
  intro s0 hs
  obtain ⟨S, hS0, hSn, hv⟩ := badSlope_sub h1 h2 G hs
  refine Set.mem_iUnion.2 ⟨S, ?_⟩
  show (badPoly h1 G S).IsRoot s0
  rw [badPoly, dif_pos (And.intro hS0 hSn)]
  exact hv _ _ (genProper h1 G (eBound G.P * n) S hS0 hSn).choose_spec.1

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Fin =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Fin: a good slope defined over a finite field

* **`exists_goodSlope`**: over an infinite field some slope `s0` has `NoPMF (Qs0 P s0)`;
* **`exists_goodSlope_const`**: over `K = k̄` (`k` finite of characteristic `p`) the good slope is a constant
  (`CurveCoh.IsConst`), i.e. the good line is defined over a finite field;
* `irreducible_Qs0_ratFunc`: a good slope gives an irreducible `Qs0 P s0` over `K(b)` (Gauss).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

variable {K : Type} [Field K] {n : ℕ}

/-- **A good slope exists** over an infinite field. -/
theorem exists_goodSlope [Infinite K] (h1 : O1Stmt) (h2 : O2Stmt) (G : GoodGen K n) :
    ∃ s0 : K, NoPMF (Qs0 G.P s0) := by
  obtain ⟨s0, hs⟩ := (finite_badSlopes h1 h2 G).exists_notMem
  exact ⟨s0, not_not.1 hs⟩

/-- **A good slope defined over a finite field**, for `K = k̄`. -/
theorem exists_goodSlope_const (p : ℕ) {k : Type} [Field k] [Finite k] [CharP k p]
    [CharP (AlgebraicClosure k) p] (h1 : O1Stmt) (h2 : O2Stmt) (G : GoodGen (AlgebraicClosure k) n) :
    ∃ s0 : AlgebraicClosure k, CurveCoh.IsConst p s0 ∧ NoPMF (Qs0 G.P s0) := by
  obtain ⟨s0, hs⟩ := exists_goodSlope h1 h2 G
  exact ⟨s0, EtPi1Geo.isConst_of_isIntegral p (Fq := k) (Algebra.IsIntegral.isIntegral s0), hs⟩

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Arith =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B (route L): **one good line over a finite field**

`𝔽_q` finite of characteristic `p`, `ρ : π₁(𝔸²_{𝔽_q}) → G` with open kernel (`𝔸² = Spec 𝔽_q[X][X]`, `F2 = Frac`).
* `GoodLineData p Fq ρ`: a finite field `k' ⊇ 𝔽_q`, `s ∈ k'`, the line `lineAr Fq k' s : 𝔽_q[X][X] → k'[t]` (inner variable
  to `s·t`, outer variable to `t`), a pull point `w` of it, and
  `ρ(i_* π₁^geo(𝔸¹_{k'})) = ρ(π₁^geo(𝔸²_{𝔽_q}))` (`image_eq`);
* **`exists_goodLineData`**: such a line exists for every `ρ` with open kernel;
* `GoodLineData.image_eq_pow` (the same with `π₁^geo` written for any powers of `p`), `GoodLineData.isFrobPt`
  (Frobenius elements at points of the line are Frobenius elements at points of `𝔸²`).

Proof: `goodLine_range` (Range) for `ρ ∘ geoC` over `K = 𝔽̄_q` gives a constant slope `s0`; `k' = 𝔽_q(s0)`; the pull point
over `K` is moved to `k'` by `wLine` (LineA), and `iStar_wLine` compares the images.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB1 EtArithB3 EtPi1Geo

/-- A good line for `ρ`, over a finite field. -/
structure GoodLineData (p : ℕ) (Fq : Type) [Field Fq] {Gf : Type} [Group Gf]
    (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) : Type 1 where
  /-- the field of definition of the line -/
  k' : Type
  [fld : Field k']
  [fin : Fintype k']
  [chr : CharP k' p]
  [algk : Algebra Fq k']
  /-- the slope -/
  s : k'
  [alg : Algebra Fq[X][X] k'[X]]
  alg_eq : algebraMap Fq[X][X] k'[X] = lineAr Fq k' s
  /-- the pull point -/
  w : proChart Fq[X][X] (F2 Fq) Fq[X][X] →+* proChart k'[X] (RatFunc k') k'[X]
  hw : IsPullPt w
  image_eq : (pi1geo k'[X] (RatFunc k') p).map (ρ.comp (iStar w hw)) = (pi1geo Fq[X][X] (F2 Fq) p).map ρ

attribute [instance] GoodLineData.fld GoodLineData.fin GoodLineData.chr GoodLineData.algk GoodLineData.alg

section Data

end Data

section Image

variable (p : ℕ) [Fact p.Prime] (Fq k' K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k'] [Fintype k']
  [CharP k' p] [Field K] [IsAlgClosed K] [Algebra Fq k'] [Algebra Fq K] [Algebra k' K] [IsScalarTower Fq k' K]
  [Algebra.IsAlgebraic Fq K] [Algebra.IsAlgebraic k' K]

/-- `π₁(A2 K) → π₁(𝔸²_{𝔽_q})`, with image `π₁^geo`. -/
def geoHom : Pi1 (A2 K) (FK2 K) →* Pi1 Fq[X][X] (F2 Fq) :=
  (pi1geo Fq[X][X] (F2 Fq) (Fintype.card Fq)).subtype.comp (geoC p Fq K).toMulEquiv.toMonoidHom

theorem geoHom_apply (δ : Pi1 (A2 K) (FK2 K)) : geoHom p Fq K δ = (geoC p Fq K δ : Pi1 Fq[X][X] (F2 Fq)) := rfl

theorem continuous_geoHom : Continuous (geoHom p Fq K) :=
  continuous_subtype_val.comp (geoC p Fq K).continuous

variable {Gf : Type} [Group Gf] (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) [Algebra (A2 K) K[X]] [Algebra Fq[X][X] k'[X]]
  (wg : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X]) (hwg : IsPullPt wg)

/-- **Images of `π₁^geo`**: a good slope over `K` gives a good line over `k'`. -/
theorem image_wLine (hw : IsPullPt (wLine p Fq k' K wg))
    (hs : ((ρ.comp (geoHom p Fq K)).comp (iStar wg hwg)).range = (ρ.comp (geoHom p Fq K)).range) :
    (pi1geo k'[X] (RatFunc k') (Fintype.card k')).map (ρ.comp (iStar (wLine p Fq k' K wg) hw)) =
      (pi1geo Fq[X][X] (F2 Fq) (Fintype.card Fq)).map ρ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨σ, hσ⟩ := (cmpA1 p k' K (RatFunc K)).surjective ⟨τ, hτ⟩
    have h1 : (cmpA1 p k' K (RatFunc K) σ : Pi1 k'[X] (RatFunc k')) = τ := congrArg Subtype.val hσ
    refine ⟨geoC p Fq K (iStar wg hwg σ), (geoC p Fq K (iStar wg hwg σ)).2, ?_⟩
    rw [← h1, MonoidHom.comp_apply, iStar_wLine p Fq k' K wg hwg hw σ]
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨δ, hδ⟩ := (geoC p Fq K).surjective ⟨g, hg⟩
    have h1 : (geoC p Fq K δ : Pi1 Fq[X][X] (F2 Fq)) = g := congrArg Subtype.val hδ
    have h2 : (ρ.comp (geoHom p Fq K)) δ ∈ ((ρ.comp (geoHom p Fq K)).comp (iStar wg hwg)).range := by
      rw [hs]
      exact ⟨δ, rfl⟩
    obtain ⟨σ, hσ⟩ := h2
    refine ⟨cmpA1 p k' K (RatFunc K) σ, (cmpA1 p k' K (RatFunc K) σ).2, ?_⟩
    rw [MonoidHom.comp_apply, iStar_wLine p Fq k' K wg hwg hw σ, ← h1]
    exact hσ

end Image

end RamanujanPetersson.FibBoundB

end

end


