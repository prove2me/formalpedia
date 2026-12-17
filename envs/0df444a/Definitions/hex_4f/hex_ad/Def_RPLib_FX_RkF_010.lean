-- Prove2me | Definitions.hex_4f.hex_ad.Def_RPLib_FX_RkF_010
-- name    : RPLib_FX_RkF_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:44:32.532065+00:00
-- url     : https://prove2.me/theorems/4fad713d-47e5-595f-8a6e-9f2b801a22bb
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 010
-- statement:
--   File 010 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_OTrace`: S4-Lefschetz, L7f7: the `λ`-adic trace formula and rationality of `L(U, M, t)` over `E = Frac O`
--   * `S4.Def_RP_FibBound_B_Loc`: S4-FibBound-B, step Loc: primes over a height-one prime after localization
--   * `S4.Def_RP_FibBound_B_Prim`: S4-FibBound-B, step Prim: good generic data from a finite unramified Galois cover of `A²`
--   * `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
--   * `S4.Def_RP_RankinFamily_PureR`: S4-RankinFamily, file PureR: purity on the space-filling curve `C_r` from data on `A²` (K10)
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_05.hex_b3.Def_RPLib_FX_RkF_001
import Definitions.hex_8f.hex_df.Def_RPLib_FX_RkF_002
import Definitions.hex_78.hex_59.Def_RPLib_FX_RkF_003
import Definitions.hex_d1.hex_90.Def_RPLib_FX_RkF_005
import Definitions.hex_9b.hex_75.Def_RPLib_FX_RkF_006
import Definitions.hex_c8.hex_e1.Def_RPLib_FX_RkF_007

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 010

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_OTrace`: S4-Lefschetz, L7f7: the `λ`-adic trace formula and rationality of `L(U, M, t)` over `E = Frac O`
* `S4.Def_RP_FibBound_B_Loc`: S4-FibBound-B, step Loc: primes over a height-one prime after localization
* `S4.Def_RP_FibBound_B_Prim`: S4-FibBound-B, step Prim: good generic data from a finite unramified Galois cover of `A²`
* `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
* `S4.Def_RP_RankinFamily_PureR`: S4-RankinFamily, file PureR: purity on the space-filling curve `C_r` from data on `A²` (K10)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Lefschetz_OTrace =====
section

/-!
# S4-Lefschetz, L7f7: the `λ`-adic trace formula and rationality of `L(U, M, t)` over `E = Frac O`

The `ZlTrace` results for a coefficient tower `T` over `O` with `OTower T l` (levels local with principal maximal
ideal, free finite over some `ℤ/l^N`; e.g. the `l`-adic tower `O/l^n` of `O = O_λ`, `Def_RP_Lefschetz_OInst`):
* `IsPtSumO … m n rr x`: `x = Σ_{u ∈ U(𝔽_{q^m})} Tr(F_u⁻¹ | M_(n+1))` for valid point data of auxiliary degree `rr`;
* `trace_level_O`: at each level the alternating trace of `F^m` on the cone complex equals every such point sum
  (`lefschetz_main_O`); `lefschetz_O`: the same for `Ninf m ∈ O`; `eq_Ninf_O`: uniqueness;
* `rationality_O`: if `N_m ∈ O` are the `λ`-adic point sums, every `L ∈ E⟦t⟧` with `L(0) = 1` and
  `L' = L · Σ_k N_(k+1) t^k` satisfies `L · det(1 - F t | H²_c) = det(1 - F t | H¹_c)` over `E`; `exists_L_O`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Representation HattoriStallings Residue

section OTrace

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **The trace formula mod `λ`-level `n + 1`** over an `OTower`: for all sufficiently divisible `rr`, every point sum
equals the alternating trace of `F^m` on the level-`n + 1` cone complex. -/
theorem trace_level_O (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) {φ : Pi1 (Rfin Fq K) K}
    (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∃ R, 0 < R ∧ ∀ rr, R ∣ rr → ∀ x, IsPtSumO Fq K hq F m n rr x →
      LinearMap.trace (T.Λ (n + 1)) _ (F.ρ (n + 1) φ⁻¹ ^ m) -
        LinearMap.trace (T.Λ (n + 1)) _ (frob1 (F.ρ (n + 1))
          (pi1geo (Rfin Fq K) K (Fintype.card Fq)) φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) ^ m) +
        LinearMap.trace (T.Λ (n + 1)) _ (frob2 (F.ρ (n + 1))
          (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹)
          (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) ^ m) = x := by
  classical
  haveI := hT.good.loc n
  haveI := hT.good.fin (n + 1)
  obtain ⟨ϖ, hϖ⟩ := hT.unif n
  obtain ⟨a, ha, ha'⟩ := exists_exact_nilp hϖ
  obtain ⟨N, hN, alg, hfree, hfin⟩ := hT.zfree n
  letI := alg
  obtain ⟨Mf, hM, hMU, Gf, _, _, π, τ, hπM, hπ, hτ⟩ :=
    exists_level (Rfin Fq K) K (F.ρ (n + 1)) (F.isOpen_ker (n + 1))
  refine ⟨m * Fintype.card Gf, Nat.mul_pos hm Fintype.card_pos, fun rr hR x hx => ?_⟩
  obtain ⟨hQ, Ω, _, _, Fr, hFr, ιS, S, Fu, hS, hFu, rfl⟩ := hx
  let _ : Fintype (ConjClasses Gf) := Fintype.ofFinite _
  let _ : Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) := Fintype.ofFinite _
  let _ : ∀ s, Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s).map π) :=
    fun _ => Fintype.ofFinite _
  have h := lefschetz_main_O Fq K hq he l N ((Fintype.card Gf).factorization l) hN hlq hϖ ha ha' hM hMU π hπM hπ
    hφ le_rfl τ hm hR hQ Fr hFr ιS S hS Fu hFu
  have hs : ∀ u, τ (π (Fu u))⁻¹ = (τ.comp π) (Fu u)⁻¹ := fun u => by rw [MonoidHom.comp_apply, map_inv π]
  simp only [hs] at h
  rw [show τ (π φ⁻¹) = (τ.comp π) φ⁻¹ from rfl, hτ] at h
  exact h

end OTrace

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_FibBound_B_Loc =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Loc: primes over a height-one prime after localization

* `locSub K 𝔮`: the localization `A_𝔮` inside `K = Frac A` (as in `exists_pullPt`);
* `O6Stmt` (proved in Def_RP_FibBound_B_O6.lean, `o6_holds`): a prime `P'` of `integralClosure A L0` over `ker f` is `Q.comap iO` for a maximal `Q` of
  `integralClosure (locSub K (ker f)) L0` over `pLoc`;
* `smul_comap_iO`, **`smul_comap_eq_of_stab_top`**: `iO` is equivariant, so a full stabilizer upstairs fixes
  `Q.comap iO`.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

-- `RingHom.ker_isPrime` is a theorem, not an instance (Mathlib RingTheory.Ideal.Maps).
-- The statements below use `(RingHom.ker f).primeCompl` / `Localization.AtPrime (RingHom.ker _)`, which need it.
attribute [local instance] RingHom.ker_isPrime

open RamanujanPetersson.EtArithB3
open scoped Pointwise

  -- as in Def_RP_EtArith_B3_EmbW.lean (`exists_pullPt`)

-- O6 is PROVED in Def_RP_FibBound_B_O6.lean (`o6_holds`), by going up in
-- `integralClosure (locSub K (ker f)) L0` over the maximal `pLoc`, then Galois transitivity
-- (`Algebra.IsInvariant.exists_smul_of_under_eq`) on the primes of `integralClosure A L0` over `ker f`.
/-- **O6**: lifting a prime over `ker f` to a maximal ideal of the localized integral closure. -/
def O6Stmt : Prop :=
  ∀ {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]
    (L0 : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L0] [IsGalois K L0]
    (B : Type) [CommRing B] [IsDomain B] (f : A →+* B) (P' : Ideal (integralClosure A L0)), P'.IsPrime →
    P'.comap (algebraMap A (integralClosure A L0)) = RingHom.ker f →
    ∃ Q : Ideal (integralClosure (locSub K (RingHom.ker f)) L0), Q.IsMaximal ∧
      Q.LiesOver (pLoc (locSub K (RingHom.ker f)) f) ∧ Q.comap (iO L0 (locSub K (RingHom.ker f))) = P'
  -- from Def_RP_EtArith_B3_SepL.lean (`iO`); `pLoc` from Def_RP_FibBound_B_Res.lean
  -- CHECK: the instance `IsLocalization (ker f).primeCompl (locSub K (ker f))` is Mathlib's
  -- `Localization.isLocalization_ofField` (verified, v4.33); the prime instance comes from the local attribute

section Equiv

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

theorem smul_comap_iO (g : L0 ≃ₐ[K] L0) (Q : Ideal (integralClosure Rp L0)) :
    g • Q.comap (iO L0 Rp) = (g • Q).comap (iO L0 Rp) := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, iO_smul] -- from Def_RP_EtArith_B3_SepL.lean (`iO_smul`)
  -- CHECK: Mathlib `Ideal.mem_pointwise_smul_iff_inv_smul_mem : x ∈ a • S ↔ a⁻¹ • x ∈ S` (group action)

/-- **A full stabilizer upstairs fixes the contracted prime.** -/
theorem smul_comap_eq_of_stab_top {Q : Ideal (integralClosure Rp L0)}
    (hQ : MulAction.stabilizer (L0 ≃ₐ[K] L0) Q = ⊤) (g : L0 ≃ₐ[K] L0) :
    g • Q.comap (iO L0 Rp) = Q.comap (iO L0 Rp) := by
  have hg : g ∈ MulAction.stabilizer (L0 ≃ₐ[K] L0) Q := by
    rw [hQ]
    exact Subgroup.mem_top g
  rw [smul_comap_iO, MulAction.mem_stabilizer_iff.1 hg]

end Equiv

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

-- ===== S4.Def_RP_FibBound_B_O6 =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)

Generic form (rule 4). `A ⊂ K = Frac A` is integrally closed, `L0 / K` is finite Galois inside `K̄`,
`f : A → B` with `B` a domain, and `Rp ⊂ K` is a localization of `A` at `ker f` (in use: `locSub K (ker f)`).
For a prime `P'` of `integralClosure A L0` over `ker f`:
1. `pLoc = (ker f)·Rp` is maximal (Res). Going up gives a maximal `Q0` of `integralClosure Rp L0` over `pLoc`.
2. `Q0.comap iO` is a prime of `integralClosure A L0` over `ker f` (`comap_pLoc`, `iO_comp_algebraMap`).
3. `Gal(L0/K)` acts transitively on the primes of `integralClosure A L0` over `ker f`
   (`IsGaloisGroup.of_isFractionRing`, `Algebra.IsInvariant.exists_smul_of_under_eq`). So `P' = g • Q0.comap iO`.
4. `Q := g • Q0` lies over `pLoc`, so it is maximal (integral extension), and `Q.comap iO = P'` (`smul_comap_iO`).

* `algebraMap_Rp_S_injective`, `iO_comp_algebraMap`, `comap_pLoc`;
* `exists_max_over_of_isLocalization` (generic);
* **`o6_holds : O6Stmt`**.
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

attribute [local instance] RingHom.ker_isPrime

open RamanujanPetersson.EtArithB3
open scoped Pointwise

section Generic

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

  -- as in Def_RP_EtArith_B3_SepL.lean (`algebraMap_S_injective`; same text)

  -- from Def_RP_EtArith_B3_SepL.lean (`iO`, `iO_algebraMap`)

variable {B : Type} [CommRing B] [IsDomain B] (f : A →+* B) [IsLocalization (RingHom.ker f).primeCompl Rp]

  -- from Mathlib RingTheory.Localization.Ideal
  -- (`IsLocalization.under_map_of_isPrime_disjoint (M) (S) (hI : I.IsPrime) (hM : Disjoint ↑M ↑I) : (I.map _).under R = I`)

variable [FiniteDimensional K L0] [IsGalois K L0] [IsIntegrallyClosed A]

/-- **Generic O6.** -/
theorem exists_max_over_of_isLocalization (P' : Ideal (integralClosure A L0)) [P'.IsPrime]
    (hP : P'.comap (algebraMap A (integralClosure A L0)) = RingHom.ker f) :
    ∃ Q : Ideal (integralClosure Rp L0), Q.IsMaximal ∧ Q.LiesOver (pLoc Rp f) ∧ Q.comap (iO L0 Rp) = P' := by
  have := pLoc_isMaximal Rp f -- from Def_RP_FibBound_B_Res.lean
  obtain ⟨Q0, hQ0max, hQ0⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure Rp L0) (pLoc Rp f)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap_Rp_S_injective L0 Rp)]; exact bot_le)
  -- from Mathlib RingTheory.Ideal.GoingUp (`Ideal.exists_ideal_over_maximal_of_isIntegral [Algebra.IsIntegral R S]
  -- (P) [P.IsMaximal] (hP : ker (algebraMap R S) ≤ P) : ∃ Q, Q.IsMaximal ∧ Q.comap (algebraMap R S) = P`);
  -- `Algebra.IsIntegral Rp (integralClosure Rp L0)` is Mathlib's `integralClosure.AlgebraIsIntegral`
  have := hQ0max
  have hP0 : (Q0.comap (iO L0 Rp)).comap (algebraMap A (integralClosure A L0)) = RingHom.ker f := by
    rw [Ideal.comap_comap, iO_comp_algebraMap, ← Ideal.comap_comap, hQ0, comap_pLoc]
    -- from Mathlib RingTheory.Ideal.Maps (`Ideal.comap_comap (f) (g) : (I.comap g).comap f = I.comap (g.comp f)`)
  have : IsFractionRing (integralClosure A L0) L0 :=
    integralClosure.isFractionRing_of_finite_extension (A := A) K L0
  have := IsGaloisGroup.of_isFractionRing (L0 ≃ₐ[K] L0) A (integralClosure A L0) K L0
  -- as in Def_RP_GalCover.lean (`coverOf`); from Mathlib RingTheory.IsGaloisGroup.Basic
  -- (`IsGaloisGroup.of_isFractionRing [IsGaloisGroup G K L] [IsIntegrallyClosed A] [Algebra.IsIntegral A B]`)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A (integralClosure A L0) (L0 ≃ₐ[K] L0)
    (Q0.comap (iO L0 Rp)) P' (hP0.trans hP.symm)
  -- from Mathlib RingTheory.Invariant.Basic (`exists_smul_of_under_eq (A B G) [IsInvariant A B G] [Finite G]
  -- [SMulCommClass G A B] (P Q) [P.IsPrime] [Q.IsPrime] (hPQ : P.under A = Q.under A) : ∃ g, Q = g • P`)
  -- CHECK: `IsInvariant A B G` and `SMulCommClass G A B` come from the low-priority `IsGaloisGroup` instances;
  -- fallback: `have := IsGaloisGroup.isInvariant (G := L0 ≃ₐ[K] L0) (A := A) (B := integralClosure A L0)` first.
  have hcomap : (g • Q0).comap (algebraMap Rp (integralClosure Rp L0)) = pLoc Rp f :=
    (Ideal.under_smul Rp Q0 g).trans hQ0
    -- from Mathlib RingTheory.Ideal.Over (`Ideal.under_smul (A) (P) (g) [SMulCommClass G A B]`)
  have hmax : (g • Q0).IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := Rp) (g • Q0) (by rw [hcomap]; infer_instance)
    -- from Mathlib RingTheory.Ideal.GoingUp; `(g • Q0).IsPrime` is Mathlib's `Ideal.IsPrime.smul`
  exact ⟨g • Q0, hmax, ⟨hcomap.symm⟩, by rw [← smul_comap_iO, hg]⟩
  -- `smul_comap_iO` from Def_RP_FibBound_B_Loc.lean

end Generic

/-- **O6 holds.**
real mathematics assumed here: none (the statement is proved, generic form `exists_max_over_of_isLocalization`). -/
theorem o6_holds : O6Stmt := by
  intro A K _ _ _ _ _ _ L0 _ _ B _ _ f P' hP' hPA
  have := hP'
  exact exists_max_over_of_isLocalization L0 (locSub K (RingHom.ker f)) f P' hPA
  -- `locSub` from Def_RP_FibBound_B_Loc.lean; its `IsLocalization` instance is Mathlib's
  -- `Localization.isLocalization_ofField`

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_RankinFamily_PureR =====
section

/-!
# S4-RankinFamily, file PureR: purity on the space-filling curve `C_r` from data on `A²` (K10)

* `K8aA2 F ι' p e`: pointwise K8a on `A²` (at every Frobenius `σ` of every point of degree `m ≥ 1`, in any field
  `Ω` with a `FrobFam`, `F(σ⁻¹)` is K8a-dual with `Q = q^m`);
* `exists_isFrobLift_Cr`: `C_r` (chart `Rfin`) has a Frobenius lift;
* **`pure_Cr`**: if the geometric monodromy of `F|C_r` is that of `F` (Katz's Corollary 7, `hgeo`), `GeomMono` on
  `A²` and `K8aA2` give `‖β‖² = q^{d0}` for every eigenvalue `β` of `(F|C_r)(σ0⁻¹)` at a point of degree `d0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a Lefschetz SpaceFillA SpaceFillB EtArithB1 EtArithB3 AlgGrpA

/-- **Pointwise K8a on `A²`**: at every Frobenius `σ` (for `Fr_{e m}`, `q = p^e`) of every point of degree `m ≥ 1`
with values in any field `Ω` with a `FrobFam`, `F(σ⁻¹)` (in `ℂ` through `ι'`) is K8a-dual with `Q = q^m`. -/
def K8aA2 (Fq : Type) [Field Fq] [Fintype Fq] {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}
    (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) (ι' : O →+* ℂ) (p e : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] (Fr : FrobFam Ω p) (m : ℕ), 0 < m → ∀ u : Fq[X][X] →+* Ω, (∀ a, Fr.fr (e * m) (u a) = u a) →
    ∀ σ, IsFrobPt Fq[X][X] (F2 Fq) (Fr.fr (e * m)) u σ → K8aMat ((F0inf F σ⁻¹).map ι') ((Fintype.card Fq : ℝ) ^ m)

end

end RankinFamily
end RamanujanPetersson


end


