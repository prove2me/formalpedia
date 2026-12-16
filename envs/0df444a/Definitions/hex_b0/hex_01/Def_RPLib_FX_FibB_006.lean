-- Prove2me | Definitions.hex_b0.hex_01.Def_RPLib_FX_FibB_006
-- name    : RPLib_FX_FibB_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T17:07:11.254533+00:00
-- url     : https://prove2.me/theorems/b001f6b4-7cee-594b-a936-dff3ddbec2e9
-- title:
--   A good line in the affine plane, library file 006
-- statement:
--   File 006 of the library for the good line in the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
--   * `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
--   * `S4.Def_RP_FibBound_B_O5c`: S4-FibBound-B, second pass, O5 step 3: good generic data, and proof of O5
--
--   **Formalization note.** One file of a library formalizing a Bertini-type theorem for the étale fundamental group of the affine plane: for a homomorphism $\rho$ from $\pi_1(\mathbb A^2)$ with open kernel there is a line through the origin whose fundamental group has the same image under $\rho$. `goodLine_main` is the case of an algebraically closed base field, `exists_goodLineData` the case of a finite base field $\mathbb F_q$, where the line is defined over a finite extension of $\mathbb F_q$ and the geometric fundamental groups are compared. `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` is the Galois group of the maximal subextension of an algebraic closure of `K` that is unramified over `A`, and `pi1geo A K p` is its subgroup fixing the elements algebraic over the prime field. The proof is direct: a primitive element of the covering gives a monic polynomial over $K[x, y]$; its restriction to a line of slope $s$ factors over $K[[t]]$, degree bounds for monic factors show that only finitely many slopes are bad, and on a good line the decomposition group is everything. It builds on the fundamental group libraries `RPLib_FX_EtP1_*`, `RPLib_FX_EtArithB1_*` and `RPLib_FX_EtArithB3_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1; J.-P. Jouanolou, Théorèmes de Bertini et applications, Progress in Math. 42 (1983); N. M. Katz, Affine cohomological transforms, perversity, and monodromy, J. Amer. Math. Soc. 6 (1993), 149-222; N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132

import Mathlib
import Definitions.hex_33.hex_9a.Def_RPLib_FX_FibB_002
import Definitions.hex_4b.hex_2e.Def_RPLib_FX_FibB_003

/-!
# A good line in the affine plane, library file 006

Declarations of the formalization of a Bertini-type theorem for the étale fundamental group of the affine
plane: for a homomorphism from pi_1(A^2) with open kernel there is a line through the origin whose fundamental
group has the same image (goodLine_main over an algebraically closed field, exists_goodLineData for the
geometric fundamental groups over a finite field): factorization of a primitive polynomial over power series,
degree bounds for monic factors, finiteness of the bad slopes, decomposition groups along the line, and descent
of the line to a finite field, re-hosted declaration by declaration from the library modules below, on top of
the fundamental group libraries RPLib_FX_EtP1_*, RPLib_FX_EtArithB1_* and RPLib_FX_EtArithB3_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
* `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
* `S4.Def_RP_FibBound_B_O5c`: S4-FibBound-B, second pass, O5 step 3: good generic data, and proof of O5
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

theorem m0_isMaximal : (m0 K).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun k => ⟨MvPolynomial.C k, MvPolynomial.eval_C k⟩
  -- from Mathlib RingTheory.Ideal.Maps (`RingHom.ker_isMaximal_of_surjective (f) (hf)`),
  -- Mathlib Algebra.MvPolynomial.Eval (`MvPolynomial.eval_C : ∀ a, eval f (C a) = a`)

  -- as in Def_RP_EtArith_B3_SepL.lean (`algebraMap_S_injective`)

theorem exists_max_over_m0 : ∃ 𝔐 : Ideal (integralClosure (A2 K) M), 𝔐.IsMaximal ∧
    𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K := by
  have := m0_isMaximal K
  exact Ideal.exists_ideal_over_maximal_of_isIntegral (m0 K)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap_A2_S_injective K M)]; exact bot_le)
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

variable {M} {𝔐 : Ideal (integralClosure (A2 K) M)} [𝔐.IsMaximal]

theorem smul_isMaximal (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K)
    (h : M ≃ₐ[FK2 K] M) : (h • 𝔐).IsMaximal := by
  have hc : (h • 𝔐).comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K :=
    (Ideal.under_smul (A2 K) 𝔐 h).trans h𝔐
    -- from Mathlib RingTheory.Ideal.Over (`Ideal.under_smul (A) (P) (g) [SMulCommClass G A B]`)
  have := m0_isMaximal K
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A2 K) (h • 𝔐) (by rw [hc]; infer_instance)
  -- from Mathlib RingTheory.Ideal.GoingUp; `(h • 𝔐).IsPrime` is Mathlib's `Ideal.IsPrime.smul`

set_option maxHeartbeats 1000000 in
/-- **Trivial decomposition group** at a point over the origin. -/
theorem eq_one_of_smul_eq (hU : IsUnramifiedSub (A2 K) (FK2 K) M)
    (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K)
    (g : M ≃ₐ[FK2 K] M) (hg : g • 𝔐 = 𝔐) : g = 1 := by
  have hin : g ∈ 𝔐.inertia (M ≃ₐ[FK2 K] M) := by
    refine AddSubgroup.mem_inertia.mpr fun x => ?_ -- as in Def_RP_EtArith_B3_SepL.lean (`inertia_S_eq_bot`)
    obtain ⟨k, hk⟩ := res_eq_const K M h𝔐 x
    rw [ιM_apply] at hk
    have h1 : x - algebraMap (A2 K) (integralClosure (A2 K) M) (MvPolynomial.C k) ∈ 𝔐 :=
      Ideal.Quotient.eq.1 hk
    have h2 := smul_sub_const_mem K g x (MvPolynomial.C k) 𝔐 h1
    rw [hg] at h2
    have h3 := sub_mem h2 h1
    rwa [sub_sub_sub_cancel_right] at h3
  rw [hU 𝔐 inferInstance, Subgroup.mem_bot] at hin -- `IsUnramifiedSub` from Def_RP_GalCover.lean
  exact hin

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


