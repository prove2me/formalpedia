-- Prove2me | Definitions.hex_4b.hex_ae.Def_RPLib_FX_RkF_015
-- name    : RPLib_FX_RkF_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T00:16:41.516117+00:00
-- url     : https://prove2.me/theorems/4baef4f5-2542-5a06-a730-5904228b360b
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 015
-- statement:
--   File 015 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
--   * `S4.Def_RP_FibBound_B_O5b2`: S4-FibBound-B, O5 step 2b: the separating element `θ` (Chinese remainder theorem)
--   * `S4.Def_RP_FibBound_B_O5c`: S4-FibBound-B, second pass, O5 step 3: good generic data, and proof of O5
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_f6.hex_ec.Def_RPLib_FX_RkF_008
import Definitions.hex_72.hex_11.Def_RPLib_FX_RkF_009
import Definitions.hex_4f.hex_ad.Def_RPLib_FX_RkF_010

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 015

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
* `S4.Def_RP_FibBound_B_O5b2`: S4-FibBound-B, O5 step 2b: the separating element `θ` (Chinese remainder theorem)
* `S4.Def_RP_FibBound_B_O5c`: S4-FibBound-B, second pass, O5 step 3: good generic data, and proof of O5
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


