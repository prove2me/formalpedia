-- Prove2me | Definitions.hex_ff.hex_37.Def_RPLib_FX_FibB_007
-- name    : RPLib_FX_FibB_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T17:33:12.113459+00:00
-- url     : https://prove2.me/theorems/ff372f24-4795-5698-a3ff-e126b028756b
-- title:
--   A good line in the affine plane, library file 007
-- statement:
--   File 007 of the library for the good line in the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
--   * `S4.Def_RP_FibBound_B_O5b2`: S4-FibBound-B, O5 step 2b: the separating element `θ` (Chinese remainder theorem)
--   * `S4.Def_RP_FibBound_B_O5c`: S4-FibBound-B, second pass, O5 step 3: good generic data, and proof of O5
--   * `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
--   * `S4.Def_RP_FibBound_B_Range`: S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)
--   * `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
--
--   **Formalization note.** One file of a library formalizing a Bertini-type theorem for the étale fundamental group of the affine plane: for a homomorphism $\rho$ from $\pi_1(\mathbb A^2)$ with open kernel there is a line through the origin whose fundamental group has the same image under $\rho$. `goodLine_main` is the case of an algebraically closed base field, `exists_goodLineData` the case of a finite base field $\mathbb F_q$, where the line is defined over a finite extension of $\mathbb F_q$ and the geometric fundamental groups are compared. `Pi1 A K = maxUnram A K ≃ₐ[K] maxUnram A K` is the Galois group of the maximal subextension of an algebraic closure of `K` that is unramified over `A`, and `pi1geo A K p` is its subgroup fixing the elements algebraic over the prime field. The proof is direct: a primitive element of the covering gives a monic polynomial over $K[x, y]$; its restriction to a line of slope $s$ factors over $K[[t]]$, degree bounds for monic factors show that only finitely many slopes are bad, and on a good line the decomposition group is everything. It builds on the fundamental group libraries `RPLib_FX_EtP1_*`, `RPLib_FX_EtArithB1_*` and `RPLib_FX_EtArithB3_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1; J.-P. Jouanolou, Théorèmes de Bertini et applications, Progress in Math. 42 (1983); N. M. Katz, Affine cohomological transforms, perversity, and monodromy, J. Amer. Math. Soc. 6 (1993), 149-222; N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132

import Mathlib
import Definitions.hex_4f.hex_de.Def_RPLib_FX_FibB_004
import Definitions.hex_e4.hex_60.Def_RPLib_FX_FibB_005
import Definitions.hex_b0.hex_01.Def_RPLib_FX_FibB_006

/-!
# A good line in the affine plane, library file 007

Declarations of the formalization of a Bertini-type theorem for the étale fundamental group of the affine
plane: for a homomorphism from pi_1(A^2) with open kernel there is a line through the origin whose fundamental
group has the same image (goodLine_main over an algebraically closed field, exists_goodLineData for the
geometric fundamental groups over a finite field): factorization of a primitive polynomial over power series,
degree bounds for monic factors, finiteness of the bad slopes, decomposition groups along the line, and descent
of the line to a finite field, re-hosted declaration by declaration from the library modules below, on top of
the fundamental group libraries RPLib_FX_EtP1_*, RPLib_FX_EtArithB1_* and RPLib_FX_EtArithB3_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
* `S4.Def_RP_FibBound_B_O5b2`: S4-FibBound-B, O5 step 2b: the separating element `θ` (Chinese remainder theorem)
* `S4.Def_RP_FibBound_B_O5c`: S4-FibBound-B, second pass, O5 step 3: good generic data, and proof of O5
* `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
* `S4.Def_RP_FibBound_B_Range`: S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)
* `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
-/

set_option autoImplicit false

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

variable {M} {𝔐 : Ideal (integralClosure (A2 K) M)} [𝔐.IsMaximal]

  -- from Mathlib RingTheory.Ideal.GoingUp; `(h • 𝔐).IsPrime` is Mathlib's `Ideal.IsPrime.smul`

set_option maxHeartbeats 1000000 in
theorem pairwise_coprime (hU : IsUnramifiedSub (A2 K) (FK2 K) M)
    (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K) :
    Pairwise (Function.onFun IsCoprime fun h : M ≃ₐ[FK2 K] M => h • 𝔐) := by
  intro h1 h2 hne
  have := smul_isMaximal K h𝔐 h1
  have := smul_isMaximal K h𝔐 h2
  show IsCoprime (h1 • 𝔐) (h2 • 𝔐)
  refine Ideal.isCoprime_of_isMaximal fun heq => hne ?_
  -- from Mathlib RingTheory.Ideal.Operations (`Ideal.isCoprime_of_isMaximal [I.IsMaximal] [J.IsMaximal] (ne)`)
  have h3 : (h2⁻¹ * h1) • 𝔐 = 𝔐 := by
    rw [mul_smul, heq, inv_smul_smul]
  exact (inv_mul_eq_one.1 (eq_one_of_smul_eq K hU h𝔐 _ h3)).symm

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O5b2 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, O5 step 2b: the separating element `θ` (Chinese remainder theorem)
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover
open scoped Pointwise

variable (K : Type) [Field K] [IsAlgClosed K] (M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K)))
  [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M]

variable {M} {𝔐 : Ideal (integralClosure (A2 K) M)} [𝔐.IsMaximal]

set_option maxHeartbeats 1000000 in
/-- **CRT**: `θ ∈ S` with `θ ≡ dG h (mod h • 𝔐)` for every `h`. -/
theorem exists_theta_crt (hU : IsUnramifiedSub (A2 K) (FK2 K) M)
    (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K) :
    ∃ θ : integralClosure (A2 K) M, ∀ h : M ≃ₐ[FK2 K] M,
      θ - algebraMap (A2 K) (integralClosure (A2 K) M) (MvPolynomial.C (dG K M h)) ∈ h • 𝔐 :=
  Ideal.exists_forall_sub_mem_ideal (pairwise_coprime K hU h𝔐)
    (fun h => algebraMap (A2 K) (integralClosure (A2 K) M) (MvPolynomial.C (dG K M h)))

set_option maxHeartbeats 1000000 in
omit [𝔐.IsMaximal] in
/-- The conjugates of a CRT element: `g • θ ≡ dG g⁻¹ (mod 𝔐)`. -/
theorem mk_smul_theta {θ : integralClosure (A2 K) M}
    (hθ : ∀ h : M ≃ₐ[FK2 K] M,
      θ - algebraMap (A2 K) (integralClosure (A2 K) M) (MvPolynomial.C (dG K M h)) ∈ h • 𝔐)
    (g : M ≃ₐ[FK2 K] M) : Ideal.Quotient.mk 𝔐 (g • θ) = ιM K M 𝔐 (dG K M g⁻¹) := by
  have h1 := smul_sub_const_mem K g θ (MvPolynomial.C (dG K M g⁻¹)) (g⁻¹ • 𝔐) (hθ g⁻¹)
  have h2 : g • (g⁻¹ • 𝔐) = 𝔐 := smul_inv_smul g 𝔐
  rw [h2] at h1
  rw [ιM_apply]
  exact Ideal.Quotient.eq.2 h1

set_option maxHeartbeats 1000000 in
/-- **The separating element** `θ`. -/
theorem exists_theta (hU : IsUnramifiedSub (A2 K) (FK2 K) M)
    (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K) :
    ∃ θ : integralClosure (A2 K) M,
      (∀ g : M ≃ₐ[FK2 K] M, Ideal.Quotient.mk 𝔐 (g • θ) = ιM K M 𝔐 (dG K M g⁻¹)) ∧
      (∀ g : M ≃ₐ[FK2 K] M, g • θ = θ → g = 1) := by
  obtain ⟨θ, hθ⟩ := exists_theta_crt K hU h𝔐
  have hres := mk_smul_theta K hθ
  refine ⟨θ, hres, fun g hg => ?_⟩
  have h1 : Ideal.Quotient.mk 𝔐 θ = ιM K M 𝔐 (dG K M g⁻¹) :=
    (congrArg (Ideal.Quotient.mk 𝔐) hg).symm.trans (hres g)
  have h2 : Ideal.Quotient.mk 𝔐 θ = ιM K M 𝔐 (dG K M 1) := by
    have h0 : θ - algebraMap (A2 K) (integralClosure (A2 K) M) (MvPolynomial.C (dG K M 1)) ∈ 𝔐 := by
      have h0 := hθ 1
      rwa [one_smul] at h0
    rw [ιM_apply]
    exact Ideal.Quotient.eq.2 h0
  have h3 := dG_injective K M (ιM_injective K M 𝔐 (h1.symm.trans h2))
  exact inv_eq_one.1 h3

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
theorem exists_goodGen_of_theta (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K)
    (θ : integralClosure (A2 K) M)
    (hres : ∀ g : M ≃ₐ[FK2 K] M, Ideal.Quotient.mk 𝔐 (g • θ) = ιM K M 𝔐 (dG K M g⁻¹))
    (hfix : ∀ g : M ≃ₐ[FK2 K] M, g • θ = θ → g = 1) :
    ∃ (G : GoodGen K (Module.finrank (FK2 K) M)) (θ : integralClosure (A2 K) M), aeval θ G.P = 0 := by
  -- `GoodGen` from Def_RP_FibBound_B_Hen.lean
  obtain e := (Finite.equivFinOfCardEq (IsGalois.card_aut_eq_finrank (FK2 K) M)).symm
  -- from Mathlib SetTheory.Cardinal.NatCard (`Finite.equivFinOfCardEq (h : Nat.card α = n)`),
  -- Mathlib FieldTheory.Galois.Basic (`IsGalois.card_aut_eq_finrank (F E) : Nat.card Gal(E/F) = finrank F E`)
  refine ⟨{ P := minpoly (A2 K) (θ : M)
            monic := minpoly.monic θ.2
            natDegree_eq := natDegree_minpoly_theta K θ hfix
            noPMF := noPMF_theta K θ
            c := fun j => dG K M (e j)⁻¹
            c_inj := (dG_injective K M).comp (inv_injective.comp e.injective)
            origin := origin_theta h𝔐 θ hres e e.injective (natDegree_minpoly_theta K θ hfix) }, θ, ?_⟩
  have h := aeval_minpoly_smul K θ 1
  rw [one_smul] at h
  exact h

end Theta

/-- **O5 holds.**
real mathematics assumed here: none (proved). -/
theorem o5_holds (K : Type) [Field K] [IsAlgClosed K] : O5Stmt K := by
  -- `O5Stmt` from Def_RP_FibBound_B_Prim.lean
  intro M _ _ hU
  obtain ⟨𝔐, h𝔐max, h𝔐⟩ := exists_max_over_m0 K M
  have := h𝔐max
  obtain ⟨θ, hres, hfix⟩ := exists_theta K hU h𝔐
  exact exists_goodGen_of_theta h𝔐 θ hres hfix

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Main2 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B (route L): **one good line**, geometric form

Assembly of the unit: O1 by `o1_holds`, O2 by `o2_holds`, O5 by `o5_holds` (O5c), O6 by `o6_holds`, and the
decomposition-group step by `surjective_of_stab_s` (O3b), which needs `A → B` onto: here `A → B` is
`slopeHom K s0`, onto by `slopeHom_surjective` (DVR).

For `K` algebraically closed, `A2 K = K[X₀,X₁]`, and `M / Frac(A2 K)` finite Galois, unramified over `A2 K`, with
`M ≤ maxUnram`:
* **`surjective_resPt_iStar_main`**: on a good slope `s0`, for every pull point `w` of the line, `res_M ∘ i_*` is onto;
* **`goodLine_main`**: a good slope exists. **`goodLine_const_main`**: over `K = k̄` one exists defined over a finite field;
* `exists_pullPt_line2`: the line has pull points; `frob_line2`: Frobenius elements transport along the line.

The form over a finite field (line over `k'`, images of `π₁^geo`) is in Def_RP_FibBound_B_Arith.lean.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

attribute [local instance] RingHom.ker_isPrime
-- `RingHom.ker_isPrime` is a theorem, not an instance (Mathlib RingTheory.Ideal.Maps)

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3
open scoped Pointwise

variable {K : Type} [Field K] [IsAlgClosed K]

-- `locSub` from Def_RP_FibBound_B_Loc.lean, `slopeHom` from Def_RP_FibBound_B_Slope.lean

  -- pattern from Def_RP_EtArith_B3_EmbW.lean (`exists_pullPt`)

/-- **One good line (route L).** -/
theorem goodLine_main (M : IntermediateField (FK2 K) (AlgebraicClosure (FK2 K)))
    [FiniteDimensional (FK2 K) M] [IsGalois (FK2 K) M] (hU : IsUnramifiedSub (A2 K) (FK2 K) M)
    (hMU : M ≤ maxUnram (A2 K) (FK2 K)) :
    ∃ s0 : K, ∀ [Algebra (A2 K) K[X]], algebraMap (A2 K) K[X] = slopeHom K s0 →
      ∀ (w : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X]) (hw : IsPullPt w),
        Function.Surjective ((resPt (A2 K) (FK2 K) hMU).comp (iStar w hw)) := by
  obtain ⟨G, θ, hθ⟩ := o5_holds K M hU -- from Def_RP_FibBound_B_O5c.lean
  have hn : 0 < Module.finrank (FK2 K) M := Module.finrank_pos
  obtain ⟨s0, hs⟩ := exists_goodSlope o1_holds o2_holds G -- from Def_RP_FibBound_B_Fin.lean
  refine ⟨s0, fun hAB w hw => ?_⟩
  exact surjective_resPt_iStar_main M hU hMU G θ hθ hn s0 hs hAB w hw

/-- **One good line defined over a finite field** (`K = k̄`, `k` finite of characteristic `p`). -/
theorem goodLine_const_main (p : ℕ) {k : Type} [Field k] [Finite k] [CharP k p] [CharP (AlgebraicClosure k) p]
    (M : IntermediateField (FK2 (AlgebraicClosure k)) (AlgebraicClosure (FK2 (AlgebraicClosure k))))
    [FiniteDimensional (FK2 (AlgebraicClosure k)) M] [IsGalois (FK2 (AlgebraicClosure k)) M]
    (hU : IsUnramifiedSub (A2 (AlgebraicClosure k)) (FK2 (AlgebraicClosure k)) M)
    (hMU : M ≤ maxUnram (A2 (AlgebraicClosure k)) (FK2 (AlgebraicClosure k))) :
    ∃ s0 : AlgebraicClosure k, IsConst p s0 ∧
      ∀ [Algebra (A2 (AlgebraicClosure k)) (AlgebraicClosure k)[X]],
        algebraMap (A2 (AlgebraicClosure k)) (AlgebraicClosure k)[X] = slopeHom (AlgebraicClosure k) s0 →
        ∀ (w : proChart (A2 (AlgebraicClosure k)) (FK2 (AlgebraicClosure k)) (A2 (AlgebraicClosure k)) →+*
            proChart (AlgebraicClosure k)[X] (RatFunc (AlgebraicClosure k)) (AlgebraicClosure k)[X])
          (hw : IsPullPt w), Function.Surjective ((resPt _ _ hMU).comp (iStar w hw)) := by
  -- from Def_RP_CurveCoh_Curve.lean (`IsConst`)
  obtain ⟨G, θ, hθ⟩ := o5_holds (AlgebraicClosure k) M hU
  have hn : 0 < Module.finrank (FK2 (AlgebraicClosure k)) M := Module.finrank_pos
  obtain ⟨s0, hc, hs⟩ := exists_goodSlope_const p o1_holds o2_holds G -- from Def_RP_FibBound_B_Fin.lean
  exact ⟨s0, hc, fun hAB w hw => surjective_resPt_iStar_main M hU hMU G θ hθ hn s0 hs hAB w hw⟩

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_Range =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)

* `range_comp_eq_of_surj`: if `π : π₁(A) → G` factors through a finite level `M` and `res_M ∘ j` is onto, then
  `π ∘ j` and `π` have the same image;
* **`goodLine_range`**: over `K = k̄` (`k` finite), every `ρ : π₁(A²_K) → G` with open kernel has a slope `s0`,
  defined over a finite field, with `ρ(i_* π₁(ℓ)) = ρ(π₁(A²_K))` for the line `ℓ : X₀ = s0·X₁` and every pull point.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3

/-- **The good line for `ρ`, geometric form.** -/
theorem goodLine_range (p : ℕ) {k : Type} [Field k] [Finite k] [CharP k p] [CharP (AlgebraicClosure k) p]
    {Gf : Type} [Group Gf] (ρ : Pi1 (A2 (AlgebraicClosure k)) (FK2 (AlgebraicClosure k)) →* Gf)
    (hρ : IsOpen (ρ.ker : Set (Pi1 (A2 (AlgebraicClosure k)) (FK2 (AlgebraicClosure k))))) :
    ∃ s0 : AlgebraicClosure k, IsConst p s0 ∧
      ∀ [Algebra (A2 (AlgebraicClosure k)) (AlgebraicClosure k)[X]],
        algebraMap (A2 (AlgebraicClosure k)) (AlgebraicClosure k)[X] = slopeHom (AlgebraicClosure k) s0 →
        ∀ (w : proChart (A2 (AlgebraicClosure k)) (FK2 (AlgebraicClosure k)) (A2 (AlgebraicClosure k)) →+*
            proChart (AlgebraicClosure k)[X] (RatFunc (AlgebraicClosure k)) (AlgebraicClosure k)[X])
          (hw : IsPullPt w), (ρ.comp (iStar w hw)).range = ρ.range := by
  obtain ⟨M, hM, -, hfix⟩ := exists_unramSet_fix (A2 (AlgebraicClosure k)) (FK2 (AlgebraicClosure k))
    ρ.ker hρ ∅ (fun x hx => absurd hx (Finset.notMem_empty x))
  have hMU : M ≤ maxUnram (A2 (AlgebraicClosure k)) (FK2 (AlgebraicClosure k)) := le_maxUnram_of_mem hM
  have := hM.1
  have := hM.2.1
  have hker : ∀ σ, resPt (A2 (AlgebraicClosure k)) (FK2 (AlgebraicClosure k)) hMU σ = 1 → ρ σ = 1 :=
    fun σ hσ => MonoidHom.mem_ker.1 (hfix σ (fix_of_resPt_eq_one hMU hσ))
  obtain ⟨s0, hs0, hsurj⟩ := goodLine_const_main p M hM.2.2 hMU
  exact ⟨s0, hs0, fun hAB w hw => range_comp_eq_of_surj hMU ρ hker (iStar w hw) (hsurj hAB w hw)⟩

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

end Image

/-- **One good line over a finite field** (route L): for every `ρ : π₁(𝔸²_{𝔽_q}) → G` with open kernel there is a line
`𝔸¹_{k'} → 𝔸²_{𝔽_q}`, `k'` finite, with `ρ(π₁^geo(𝔸¹_{k'})) = ρ(π₁^geo(𝔸²_{𝔽_q}))`. -/
theorem exists_goodLineData (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p] {Gf : Type}
    [Group Gf] (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq)))) :
    Nonempty (GoodLineData p Fq ρ) := by
  have : CharP (AlgebraicClosure Fq) p :=
    charP_of_injective_algebraMap (algebraMap Fq (AlgebraicClosure Fq)).injective p
  have hρg : IsOpen ((ρ.comp (geoHom p Fq (AlgebraicClosure Fq))).ker :
      Set (Pi1 (A2 (AlgebraicClosure Fq)) (FK2 (AlgebraicClosure Fq)))) :=
    hρ.preimage (continuous_geoHom p Fq (AlgebraicClosure Fq))
  obtain ⟨s0, -, hline⟩ := goodLine_range p (ρ.comp (geoHom p Fq (AlgebraicClosure Fq))) hρg
  let : Algebra (A2 (AlgebraicClosure Fq)) (AlgebraicClosure Fq)[X] := (slopeHom (AlgebraicClosure Fq) s0).toAlgebra
  obtain ⟨wg, hwg⟩ := exists_pullPt_line2 s0
  have hs := hline rfl wg hwg
  have hint : IsIntegral Fq s0 := Algebra.IsIntegral.isIntegral s0
  have : FiniteDimensional Fq (IntermediateField.adjoin Fq {s0}) := IntermediateField.adjoin.finiteDimensional hint
  have : Finite (IntermediateField.adjoin Fq {s0}) := Module.finite_of_finite Fq
  let : Fintype (IntermediateField.adjoin Fq {s0}) := Fintype.ofFinite _
  have : CharP (IntermediateField.adjoin Fq {s0}) p :=
    charP_of_injective_algebraMap (algebraMap Fq (IntermediateField.adjoin Fq {s0})).injective p
  let s : IntermediateField.adjoin Fq {s0} := ⟨s0, IntermediateField.mem_adjoin_simple_self Fq s0⟩
  let : Algebra Fq[X][X] (IntermediateField.adjoin Fq {s0})[X] :=
    (lineAr Fq (IntermediateField.adjoin Fq {s0}) s).toAlgebra
  have hw : IsPullPt (wLine p Fq (IntermediateField.adjoin Fq {s0}) (AlgebraicClosure Fq) wg) :=
    isPullPt_wLine p Fq (IntermediateField.adjoin Fq {s0}) (AlgebraicClosure Fq) s rfl rfl wg hwg
  have himg := image_wLine p Fq (IntermediateField.adjoin Fq {s0}) (AlgebraicClosure Fq) ρ wg hwg hw hs
  rw [pi1geo_card p, pi1geo_card p] at himg
  exact ⟨{ k' := IntermediateField.adjoin Fq {s0}
           s := s
           alg_eq := rfl
           w := wLine p Fq (IntermediateField.adjoin Fq {s0}) (AlgebraicClosure Fq) wg
           hw := hw
           image_eq := himg }⟩

end RamanujanPetersson.FibBoundB

end

end


