-- Prove2me | Definitions.hex_f6.hex_ec.Def_RPLib_FX_RkF_008
-- name    : RPLib_FX_RkF_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:34:33.278713+00:00
-- url     : https://prove2.me/theorems/f6ec319b-39cd-5ff3-91f6-52843e2cb1df
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 008
-- statement:
--   File 008 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
--   * `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
--   * `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
--   * `S4.Def_RP_FibBound_B_O5c`: S4-FibBound-B, second pass, O5 step 3: good generic data, and proof of O5
--   * `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
--   * `S4.Def_RP_SpaceFill_A_ChebA2`: S4-SpaceFill-A, file ChebA2: **Chebotarev on `A²` over a finite field**
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_8f.hex_df.Def_RPLib_FX_RkF_002
import Definitions.hex_78.hex_59.Def_RPLib_FX_RkF_003
import Definitions.hex_14.hex_ed.Def_RPLib_FX_RkF_004
import Definitions.hex_c8.hex_e1.Def_RPLib_FX_RkF_007

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 008

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
* `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
* `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
* `S4.Def_RP_FibBound_B_O5c`: S4-FibBound-B, second pass, O5 step 3: good generic data, and proof of O5
* `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
* `S4.Def_RP_SpaceFill_A_ChebA2`: S4-SpaceFill-A, file ChebA2: **Chebotarev on `A²` over a finite field**
-/

set_option autoImplicit false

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

theorem ιM_apply (k : K) :
    ιM K M 𝔐 k = Ideal.Quotient.mk 𝔐 (algebraMap (A2 K) (integralClosure (A2 K) M) (MvPolynomial.C k)) :=
  rfl

variable {𝔐}

set_option maxHeartbeats 1000000 in
theorem mk_algebraMap_eq_const (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K)
    (a : A2 K) : Ideal.Quotient.mk 𝔐 (algebraMap (A2 K) (integralClosure (A2 K) M) a) =
      ιM K M 𝔐 (MvPolynomial.eval (0 : Fin 2 → K) a) := by
  rw [ιM_apply]
  refine Ideal.Quotient.eq.2 ?_
  rw [← map_sub, ← Ideal.mem_comap, h𝔐, m0, RingHom.mem_ker, map_sub, MvPolynomial.eval_C, sub_self]
  -- from Mathlib RingTheory.Ideal.Quotient.Defs (`Ideal.Quotient.eq : mk I x = mk I y ↔ x - y ∈ I`)

set_option maxHeartbeats 1000000 in
theorem ιM_comp (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K) :
    (ιM K M 𝔐).comp (MvPolynomial.eval (0 : Fin 2 → K)) =
      (Ideal.Quotient.mk 𝔐).comp (algebraMap (A2 K) (integralClosure (A2 K) M)) := by
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply]
  rw [mk_algebraMap_eq_const K M h𝔐 a]

set_option maxHeartbeats 1000000 in
/-- **Residues upstairs are constants** (`K` algebraically closed). -/
theorem res_eq_const [IsAlgClosed K] [𝔐.IsMaximal]
    (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K) (x : integralClosure (A2 K) M) :
    ∃ k : K, Ideal.Quotient.mk 𝔐 x = ιM K M 𝔐 k := by
  obtain ⟨p, hp, hpx⟩ := Algebra.IsIntegral.isIntegral (R := A2 K) x
  -- `IsIntegral R x` unfolds to `∃ p, p.Monic ∧ p.eval₂ (algebraMap R _) x = 0`
  obtain ⟨k, hk⟩ := RamanujanPetersson.EtArithB3.mem_range_of_splits
    (IsAlgClosed.splits (p.map (MvPolynomial.eval (0 : Fin 2 → K)))) (hp.map _) (ιM K M 𝔐)
    (x := Ideal.Quotient.mk 𝔐 x)
    (by rw [Polynomial.map_map, ιM_comp K M h𝔐, Polynomial.eval_map, ← Polynomial.hom_eval₂, hpx, map_zero])
  -- from Def_RP_EtArith_B3_Act.lean (`mem_range_of_splits (hf : f.Splits) (hm : f.Monic) (i) (hx) : x ∈ i.range`),
  -- Mathlib FieldTheory.IsAlgClosed.Basic (`IsAlgClosed.splits p`), Mathlib Algebra.Polynomial.Eval.Coeff
  -- (`Polynomial.hom_eval₂ : g (p.eval₂ f x) = p.eval₂ (g.comp f) (g x)`)
  exact ⟨k, hk.symm⟩

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O5b =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin

`K = K̄`, `M / FK2 K` finite Galois and unramified over `A2 K`, `G = Gal(M / FK2 K)`, `𝔐` maximal over `m0`.
* `eq_one_of_smul_eq`: the decomposition group of `𝔐` is trivial. An element fixing `𝔐` acts trivially on
  `S ⧸ 𝔐 = K` (`res_eq_const`), so it is inertia, and inertia is trivial (`IsUnramifiedSub`).
* `pairwise_coprime`: the conjugates `h • 𝔐` are pairwise distinct maximal ideals, hence pairwise coprime.
* `dG : G → K` injective (`K` is infinite).
* **`exists_theta`** (CRT, `Ideal.exists_forall_sub_mem_ideal`): `θ ∈ S` with `θ ≡ dG h (mod h • 𝔐)`. Then
  `g • θ ≡ dG g⁻¹ (mod 𝔐)`, and `g • θ = θ` forces `g = 1`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover
open scoped Pointwise

variable (K : Type) [Field K] [IsAlgClosed K] (M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K)))
  [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M]

  -- from Mathlib Data.Fintype.EquivFin (`Infinite.natEmbedding`), Mathlib Data.Finite.Defs (`Finite.equivFin`)
  -- CHECK: `Infinite K` from `IsAlgClosed K` (Mathlib instance) and `Finite (M ≃ₐ[FK2 K] M)` (finite-dimensional)

theorem dG_injective : Function.Injective (dG K M) :=
  (Infinite.natEmbedding K).injective.comp (Fin.val_injective.comp (Finite.equivFin (M ≃ₐ[FK2 K] M)).injective)

  -- from Mathlib RingTheory.Ideal.GoingUp; `(h • 𝔐).IsPrime` is Mathlib's `Ideal.IsPrime.smul`

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O5c1 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover
open scoped Pointwise

section Generic

end Generic

section Theta

variable (K : Type) [Field K] [IsAlgClosed K] {M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K))}
  [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M]

theorem aeval_minpoly_smul (θ : integralClosure (A2 K) M) (g : M ≃ₐ[FK2 K] M) :
    aeval (g • θ) (minpoly (A2 K) (θ : M)) = 0 := by
  apply Subtype.ext
  rw [Polynomial.aeval_subalgebra_coe, ZeroMemClass.coe_zero]
  -- from Mathlib Algebra.Polynomial.AlgebraMap (`aeval_subalgebra_coe (g) (s) (f) : (aeval f g : A) = aeval (f : A) g`)
  show aeval ((g.toAlgHom.restrictScalars (A2 K)) (θ : M)) (minpoly (A2 K) (θ : M)) = 0
  -- CHECK: `↑(g • θ)` is `g ↑θ` by `rfl` (`integralClosure.coe_smul`, `AlgEquiv.smul_def`)
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  -- from Mathlib Algebra.Polynomial.AlgebraMap (`aeval_algHom_apply : aeval (f x) p = f (aeval x p)`)

  -- from Mathlib FieldTheory.Galois.Basic (`IsGalois.fixedField_fixingSubgroup (K)`, `IntermediateField.fixedField_bot`)

  -- from Mathlib FieldTheory.Minpoly.IsIntegrallyClosed (`minpoly.isIntegrallyClosed_eq_field_fractions' (K) (hs)`),
  -- Mathlib FieldTheory.IntermediateField.Adjoin.Basic (`adjoin.finrank (hx)`, `finrank_top'`)
  -- CHECK: `IsIntegrallyClosed (A2 K)` from Mathlib's UFD instance (`MvPolynomial` over a field is a UFD;
  -- `UniqueFactorizationMonoid.instIsIntegrallyClosed`, RingTheory.Polynomial.RationalRoot)

theorem noPMF_theta (θ : integralClosure (A2 K) M) :
    NoPMF ((minpoly (A2 K) (θ : M)).map (algebraMap (A2 K) (FK2 K))) := by
  have hint : IsIntegral (A2 K) (θ : M) := θ.2
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (FK2 K) hint]
  exact noPMF_of_irreducible (minpoly.irreducible (Algebra.IsIntegral.isIntegral _))
  -- from Def_RP_FibBound_B_NoPMF.lean (`NoPMF`, `noPMF_of_irreducible`)

end Theta

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O5c =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O5 step 3: good generic data, and proof of O5

`θ` from `exists_theta`, `θ' = (θ : M)`, `P := minpoly (A2 K) θ'` (monic, coefficients in `A2 K`).
* `aeval_minpoly_smul`: every conjugate `g • θ` is a root of `P` in `S`;
* `adjoin_theta_eq_top`: `FK2 K⟮θ'⟯ = M` (its fixing subgroup is trivial by `hfix`; Galois correspondence);
* `natDegree_minpoly_theta`: `deg P = [M : FK2 K]` (Gauss: `minpoly` over `FK2 K` is the image of `P`);
* `noPMF_theta`: `P` stays irreducible over `FK2 K`;
* `origin_theta`: `P(0, 0; T) = ∏_j (T - dG (e j)⁻¹)`, the roots being the residues of the `n` conjugates
  (`eq_prod_of_roots` over the domain `S ⧸ 𝔐`, then injectivity of `ιM`);
* **`o5_holds K : O5Stmt K`**.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover
open scoped Pointwise

section Theta

variable (K : Type) [Field K] [IsAlgClosed K] {M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K))}
  [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M]

variable {K} {𝔐 : Ideal (integralClosure (A2 K) M)} [𝔐.IsMaximal]

set_option maxHeartbeats 1000000 in
omit [𝔐.IsMaximal] in
/-- The residue of a conjugate of `θ` is a root of the minimal polynomial, read in `S ⧸ 𝔐`. -/
theorem eval₂_residue (θ : integralClosure (A2 K) M)
    (hres : ∀ g : M ≃ₐ[FK2 K] M, Ideal.Quotient.mk 𝔐 (g • θ) = ιM K M 𝔐 (dG K M g⁻¹)) (g : M ≃ₐ[FK2 K] M) :
    (minpoly (A2 K) (θ : M)).eval₂ ((Ideal.Quotient.mk 𝔐).comp (algebraMap (A2 K) (integralClosure (A2 K) M)))
      (ιM K M 𝔐 (dG K M g⁻¹)) = 0 := by
  rw [← hres g, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, aeval_minpoly_smul K θ g, map_zero]

set_option maxHeartbeats 1000000 in
theorem origin_theta (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K)
    (θ : integralClosure (A2 K) M)
    (hres : ∀ g : M ≃ₐ[FK2 K] M, Ideal.Quotient.mk 𝔐 (g • θ) = ιM K M 𝔐 (dG K M g⁻¹))
    {n : ℕ} (r : Fin n → (M ≃ₐ[FK2 K] M)) (hr : Function.Injective r)
    (hn : (minpoly (A2 K) (θ : M)).natDegree = n) :
    (minpoly (A2 K) (θ : M)).map (MvPolynomial.eval (0 : Fin 2 → K)) = ∏ j, (X - C (dG K M (r j)⁻¹)) :=
  have : IsDomain (integralClosure (A2 K) M ⧸ 𝔐) := Ideal.Quotient.isDomain 𝔐
  map_eq_prod_of_roots (minpoly.monic θ.2) _ (ιM K M 𝔐) _ (ιM_comp K M h𝔐) _
    ((dG_injective K M).comp (inv_injective.comp hr)) hn fun j => eval₂_residue θ hres (r j)

end Theta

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

end Image

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_SpaceFill_A_ChebA2 =====
section

/-!
# S4-SpaceFill-A, file ChebA2: **Chebotarev on `A²` over a finite field**

* `ChebAt p e Fq Fr ρ r`: every `t ∈ ρ(π₁^geo(A²))` is `ρ(E)` for a degree-`p^(e r)` Frobenius element `E` at a point
  of `A²` with values in `𝔽_(p^(e r))`;
* **`chebA2`**: `ChebAt` holds for all `r ≥ r₀` with `N ∣ r`.

Proof: a good line `A¹_{k'} → A²` (S4-FibBound-B `exists_goodLineData`: the images of the two geometric fundamental
groups under `ρ` agree), Chebotarev on `A¹_{k'}` (`chebA1`) for `ρ ∘ i_*`, and `i_*` of a Frobenius element at a point of
the line is a Frobenius element at the image point (`GoodLineData.isFrobPt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB1 EtArithB3 Lefschetz FibBoundB Polynomial

/-- Chebotarev on `A²` at level `r`: every `t ∈ ρ(π₁^geo)` is `ρ(E)` for a degree-`fr (e * r)` Frobenius element `E`
at a point of level `r`. -/
def ChebAt (p e : ℕ) (Fq : Type) [Field Fq] {Ω : Type} [Field Ω] (Fr : FrobFam Ω p) {Gf : Type}
    [Group Gf] (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) (r : ℕ) : Prop :=
  ∀ t ∈ (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map ρ, ∃ (u : Fq[X][X] →+* Ω) (E : Pi1 Fq[X][X] (F2 Fq)),
    (∀ a, Fr.fr (e * r) (u a) = u a) ∧ IsFrobPt Fq[X][X] (F2 Fq) (Fr.fr (e * r)) u E ∧ ρ E = t

end RamanujanPetersson.SpaceFillA

end


end


