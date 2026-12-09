-- Prove2me | Definitions.hex_a8.hex_a9.Def_RPLib_FX_Lisse2D_062
-- name    : RPLib_FX_Lisse2D_062
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:22:25.677754+00:00
-- url     : https://prove2.me/theorems/a8a95c38-46fd-59f6-8523-34b406a798f7
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 062
-- statement:
--   File 062 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
--   * `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_Cone_ResStab`: S4-PD E4S arithmetic ResA, part 1: stabilisers in `π₁^geo` and Kummer characters under conjugation
--   * `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
--   * `S4.Def_RP_EtCompact_RelA0a`: S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_3b.hex_1e.Def_RPLib_FX_Lisse2D_046
import Definitions.hex_17.hex_d6.Def_RPLib_FX_Lisse2D_047
import Definitions.hex_6f.hex_4f.Def_RPLib_FX_Lisse2D_049
import Definitions.hex_a1.hex_72.Def_RPLib_FX_Lisse2D_050
import Definitions.hex_6a.hex_6a.Def_RPLib_FX_Lisse2D_051
import Definitions.hex_98.hex_5c.Def_RPLib_FX_Lisse2D_052
import Definitions.hex_00.hex_5e.Def_RPLib_FX_Lisse2D_053
import Definitions.hex_95.hex_39.Def_RPLib_FX_Lisse2D_055

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 062

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_CP4a_Res`: S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants
* `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_Cone_ResStab`: S4-PD E4S arithmetic ResA, part 1: stabilisers in `π₁^geo` and Kummer characters under conjugation
* `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
* `S4.Def_RP_EtCompact_RelA0a`: S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_InGal =====
section

/-!
# S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart

Abstract setting of `GenBr.toPi1`: `Ω` separably closed over `κ`, `K → κ` onto, `emb : K_U → Ω`. For a base ring
`R0 → K` let `B = integralClosure R0 Ω` and `C = proChart A K R0 = integralClosure R0 K_U` (so `emb : C → B`).
For a prime `𝔓` of `B` with `P' = 𝔓 ∩ C`:

* `toPi1_mem_inertia`: if `σ ∈ Gal(Ω/κ)` stabilizes `𝔓` and `B/𝔓` is the image of `R0`, then `toPi1 σ ∈ I(P')`;
* **`exists_lift_stab`**: every `g ∈ π₁` fixing `P'` lifts to `σ ∈ Gal(Ω/κ)` stabilizing `𝔓` (transitivity of the
  profinite group `Gal(Ω/E_κ)` on the primes of `B` over `P'`, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).
-/

set_option autoImplicit false

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.InGal

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]
variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [Algebra R0 κ] [Algebra R0 Ω] [IsScalarTower R0 K Ω] [IsScalarTower R0 κ Ω]

section Lift

variable (h : Function.Surjective (algebraMap K κ))

attribute [local instance high] algCB

attribute [local instance high] smulCB

variable [IsGalois κ Ω]

attribute [local instance] isInvariant_CB

/-- `B` with the discrete topology. -/
abbrev topB : TopologicalSpace (integralClosure R0 Ω) := ⊥

attribute [local instance] topB

instance discB : DiscreteTopology (integralClosure R0 Ω) := ⟨rfl⟩

instance contB : ContinuousSMul (Ω ≃ₐ[Eκ A K Ω κ h] Ω) (integralClosure R0 Ω) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun b => ?_
  have e : (MulAction.stabilizer (Ω ≃ₐ[Eκ A K Ω κ h] Ω) b : Set (Ω ≃ₐ[Eκ A K Ω κ h] Ω)) =
      MulAction.stabilizer (Ω ≃ₐ[Eκ A K Ω κ h] Ω) (b : Ω) := by
    ext τ
    exact ⟨fun hτ => congrArg Subtype.val hτ, fun hτ => Subtype.ext hτ⟩
  rw [e]
  exact stabilizer_isOpen_of_isIntegral (b : Ω)

theorem smul_resκ (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) (J : Ideal (integralClosure R0 Ω)) : resκ A K Ω κ h τ • J = τ • J := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact Iff.rfl

omit [IsGalois κ Ω] in
theorem comap_smul (σ : Ω ≃ₐ[κ] Ω) (PP : Ideal (integralClosure R0 Ω)) :
    (σ • PP).comap (embC A K Ω R0) = toPi1 A K Ω κ σ • PP.comap (embC A K Ω R0) := by
  ext c
  rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_comap, ← map_inv, embC_toPi1]

include h in
/-- **Lifting**: every `g ∈ π₁` stabilizing `P' = 𝔓 ∩ C` is `toPi1 σ` for some `σ ∈ Gal(Ω/κ)` stabilizing `𝔓`. -/
theorem exists_lift_stab (PP : Ideal (integralClosure R0 Ω)) [PP.IsPrime] (g : Pi1 A K)
    (hg : g • PP.comap (embC A K Ω R0) = PP.comap (embC A K Ω R0)) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ • PP = PP ∧ toPi1 A K Ω κ σ = g := by
  obtain ⟨σ1, rfl⟩ := toPi1_surjective A K Ω κ h g
  have hQ : (σ1 • PP).IsPrime := Ideal.IsPrime.smul σ1
  have hPQ : (σ1 • PP).under (proChart A K R0) = PP.under (proChart A K R0) := by
    change (σ1 • PP).comap (embC A K Ω R0) = PP.comap (embC A K Ω R0)
    rw [comap_smul, hg]
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := proChart A K R0)
    (G := Ω ≃ₐ[Eκ A K Ω κ h] Ω) (σ1 • PP) PP hPQ
  refine ⟨resκ A K Ω κ h τ * σ1, ?_, ?_⟩
  · rw [mul_smul, smul_resκ, ← hτ]
  · rw [map_mul, toPi1_resκ, one_mul]

end Lift

end RamanujanPetersson.EtCompact.InGal

end

end

-- ===== S4.Def_RP_CP4a_Res =====
section

/-!
# S4-CP4a, part e1: residues of boundary primes of the pro-chart are constants

For a nonzero prime `Q` of the pro-chart `B = proChart A K R0` with finite residue ring `R0 ⧸ (Q ∩ R0)` of order a
power of `q = p^e`, and assuming `K_U` contains primitive `(q^a - 1)`-th roots of unity for every `a ≥ 1`:

* `constSub`: the constants of `K_U` that lie in `B` form a subring;
* `const_eq_of_sub_mem`: two constants congruent mod a proper ideal are equal;
* `exists_const_sub_mem`: every element of `B` is congruent mod `Q` to a constant;
* `resEquiv`: so `constSub ≃+* B ⧸ Q`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section Field

end Field

section Res

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
  (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  (p e : ℕ) [hp : Fact p.Prime] [CharP K p]

variable {A K R0 p e}

/-- Every element of the pro-chart is congruent to a constant modulo a prime `Q` as above. -/
theorem exists_const_sub_mem (he : 0 < e)
    (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
    {Q : Ideal (proChart A K R0)} [Q.IsPrime]
    [Finite (R0 ⧸ Q.under R0)] (hcard : ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d) (x : proChart A K R0) :
    ∃ c ∈ constSub A K R0 p e, x - c ∈ Q := by
  classical
  obtain ⟨a, ha, hxa⟩ := exists_pow_sub_mem hcard x
  obtain ⟨ζ, hζp⟩ := hζ a ha
  have hk1 : 1 < (p ^ e) ^ a := by rw [← pow_mul]; exact one_lt_pow_p (p := p) (Nat.mul_pos he ha)
  set k := (p ^ e) ^ a - 1 with hk
  have hkpos : 0 < k := by omega
  have hζc : IsConst (p ^ e) ζ := by
    refine ⟨a, ha, ?_⟩
    have h1 : ζ ^ k = 1 := hζp.pow_eq_one
    calc ζ ^ (p ^ e) ^ a = ζ ^ (k + 1) := by rw [hk, Nat.sub_add_cancel hk1.le]
      _ = ζ := by rw [pow_succ, h1, one_mul]
  let ζB : proChart A K R0 := mkConst he ζ hζc
  have hζB : IsPrimitiveRoot ζB k :=
    IsPrimitiveRoot.of_map_of_injective (f := (integralClosure R0 (maxUnram A K)).val) hζp Subtype.val_injective
  have hprod := congrArg (Polynomial.eval x) (Polynomial.X_pow_sub_one_eq_prod hkpos hζB)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at hprod
  have hsplit : x ^ (p ^ e) ^ a - x = x * (x ^ k - 1) := by
    rw [mul_sub, mul_one, ← pow_succ', hk, Nat.sub_add_cancel hk1.le]
  rw [hsplit] at hxa
  rcases (Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› hxa) with h0 | h1
  · exact ⟨0, zero_mem _, by simpa using h0⟩
  · rw [hprod] at h1
    obtain ⟨μ, hμ, hμQ⟩ := Ideal.IsPrime.prod_mem_iff.1 h1
    refine ⟨μ, ?_, hμQ⟩
    have hμk : μ ^ k = 1 := (mem_nthRootsFinset hkpos _).1 hμ
    refine ⟨a, ha, ?_⟩
    have : (μ : maxUnram A K) ^ k = 1 := by
      rw [← Subalgebra.coe_pow, hμk]; rfl
    calc (μ : maxUnram A K) ^ (p ^ e) ^ a = (μ : maxUnram A K) ^ (k + 1) := by rw [hk, Nat.sub_add_cancel hk1.le]
      _ = μ := by rw [pow_succ, this, one_mul]

variable (A K R0 p e)

/-- The residue isomorphism `constants ≃+* B ⧸ Q` at a boundary prime. -/
def resEquiv (he : 0 < e) (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
    (Q : Ideal (proChart A K R0)) [Q.IsPrime] [Finite (R0 ⧸ Q.under R0)]
    (hcard : ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d) :
    constSub A K R0 p e ≃+* proChart A K R0 ⧸ Q :=
  RingEquiv.ofBijective ((Ideal.Quotient.mk Q).comp (constSub A K R0 p e).subtype)
    ⟨fun c c' h => Subtype.ext (const_eq_of_sub_mem he (Ideal.IsPrime.ne_top ‹_›) c.2 c'.2
        (Ideal.Quotient.eq.1 h)),
     fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc, hxc⟩ := exists_const_sub_mem he hζ hcard x
      exact ⟨⟨c, hc⟩, (Ideal.Quotient.eq.2 hxc).symm⟩⟩

theorem resEquiv_apply (he : 0 < e) (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
    (Q : Ideal (proChart A K R0)) [Q.IsPrime] [Finite (R0 ⧸ Q.under R0)]
    (hcard : ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d) (c : constSub A K R0 p e) :
    resEquiv A K R0 p e he hζ Q hcard c = Ideal.Quotient.mk Q (c : proChart A K R0) := rfl

end Res

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Bres =====
section

/-!
# S4-CP4a, part e3a: the constant residue map of a boundary prime

* `exists_frob_pow_of_finite`: two embeddings of a finite field `k ⊇ k0` into a field that agree on `k0`
  differ by a power of the `#k0`-Frobenius.
* `bres Q hQ : R0 →+* K_U`: `r ↦` the constant congruent to `r` modulo the boundary prime `Q` (via `resEquiv`),
  with `bres_spec`, `bres_eq`, `bres_isConst`, `bres_ker`, `bres_const`.
* Transport: `bres_smul` (`bres (σ Q) = σ ∘ bres Q`), `bres_geo` (`π₁^geo` does not change it), `bres_frob_pow`
  (`bres (φ^j Q) = Frob_q^j ∘ bres Q` for a Frobenius lift `φ`).
* `bres_conj`: equal residue maps force `π₁^geo`-conjugate primes (`exists_pi1geo_smul`).
* `exists_bres_eq`: every `k0`-compatible `χ : R0 →+* K_U` with nonzero kernel is `bres Q` of a boundary prime
  (lying over, `exists_frob_pow_of_finite`, then `φ^j`).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section FinFrob

end FinFrob

section Bres

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
  {p e : ℕ} [hp : Fact p.Prime] [CharP K p] (he : 0 < e)
  (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
  (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
    Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)

/-- The constant residue map at a boundary prime `Q`: `r ↦` the constant congruent to `r` mod `Q`. -/
def bres (Q : Ideal (proChart A K R0)) (hQ : IsBdryPrime A K R0 Q) : R0 →+* maxUnram A K :=
  haveI := hQ.1
  haveI := (hgood Q hQ).1
  ((integralClosure R0 (maxUnram A K)).val.toRingHom.comp (constSub A K R0 p e).subtype).comp
    ((resEquiv A K R0 p e he hζ Q (hgood Q hQ).2).symm.toRingHom.comp
      ((Ideal.Quotient.mk Q).comp (algebraMap R0 (proChart A K R0))))

theorem bres_spec (Q : Ideal (proChart A K R0)) (hQ : IsBdryPrime A K R0 Q) (r : R0) :
    ∃ c ∈ constSub A K R0 p e, ((c : proChart A K R0) : maxUnram A K) = bres he hζ hgood Q hQ r ∧
      algebraMap R0 (proChart A K R0) r - c ∈ Q := by
  haveI := hQ.1
  haveI := (hgood Q hQ).1
  refine ⟨((resEquiv A K R0 p e he hζ Q (hgood Q hQ).2).symm
    (Ideal.Quotient.mk Q (algebraMap R0 (proChart A K R0) r)) : proChart A K R0), Subtype.prop _, rfl, ?_⟩
  have h := (resEquiv A K R0 p e he hζ Q (hgood Q hQ).2).apply_symm_apply
    (Ideal.Quotient.mk Q (algebraMap R0 (proChart A K R0) r))
  rw [resEquiv_apply] at h
  exact Ideal.Quotient.eq.1 h.symm

theorem bres_eq (Q : Ideal (proChart A K R0)) (hQ : IsBdryPrime A K R0 Q) {r : R0} {c : proChart A K R0}
    (hc : c ∈ constSub A K R0 p e) (h : algebraMap R0 (proChart A K R0) r - c ∈ Q) :
    bres he hζ hgood Q hQ r = (c : maxUnram A K) := by
  obtain ⟨c0, hc0, h0, h0Q⟩ := bres_spec he hζ hgood Q hQ r
  rw [← h0]
  have h1 : c0 - c ∈ Q := by
    have h2 := Q.sub_mem h h0Q
    rwa [sub_sub_sub_cancel_left] at h2
  rw [const_eq_of_sub_mem he hQ.1.ne_top hc0 hc h1]

theorem bres_isConst (Q : Ideal (proChart A K R0)) (hQ : IsBdryPrime A K R0 Q) (r : R0) :
    IsConst (p ^ e) (bres he hζ hgood Q hQ r) := by
  obtain ⟨c, hc, hcr, -⟩ := bres_spec he hζ hgood Q hQ r
  rw [← hcr]
  exact hc

theorem bres_ker (Q : Ideal (proChart A K R0)) (hQ : IsBdryPrime A K R0 Q) (r : R0) :
    bres he hζ hgood Q hQ r = 0 ↔ r ∈ Q.under R0 := by
  constructor
  · intro h
    obtain ⟨c, -, hcr, hcQ⟩ := bres_spec he hζ hgood Q hQ r
    have hc0 : c = 0 := Subtype.ext (hcr.trans h)
    rw [hc0, sub_zero] at hcQ
    exact hcQ
  · intro h
    have h2 := bres_eq he hζ hgood Q hQ (zero_mem (constSub A K R0 p e)) (r := r) (by rw [sub_zero]; exact h)
    rw [h2]
    rfl

theorem bres_smul (σ : Pi1 A K) (Q : Ideal (proChart A K R0)) (hQ : IsBdryPrime A K R0 Q) (r : R0) :
    bres he hζ hgood (σ • Q) (isBdryPrime_smul A K R0 σ hQ) r = σ (bres he hζ hgood Q hQ r) := by
  obtain ⟨c, hc, hcr, hcQ⟩ := bres_spec he hζ hgood Q hQ r
  rw [← hcr]
  have h2 := Ideal.smul_mem_pointwise_smul σ _ Q hcQ
  rw [smul_sub, smul_algebraMap] at h2
  exact bres_eq he hζ hgood (σ • Q) _ ((mem_constSub.1 hc).map σ) h2

end Bres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Bdry =====
section

/-!
# S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)

* `trueTau D ψ`, `trueH D ψ`, `trueTau_spec` (`ψ⁻¹ • P s = h_s • P (τ s)`), `trueCompat`: the boundary permutation of
  `ψ` WITH its defining property (`BdryData.frobTau` is a bare choice without it).
* `sres D s := bres (P s)`: injective (`sres_injective`); `sres (τ s) = (sres s)^q` for `ψ = φ⁻¹` (`sres_trueTau`).
* `iterate_trueTau_eq_iff`: `τ^m s = s ↔ sres s` has values in `𝔽_{q^m}`.
* `levelField k0 M m` (`x^{q^m} = x`), `card_levelField`, `finrank_levelField` (`= m`).
* `card_fix_eq`: `#{s | τ^m s = s} = #Hom_{k0}(R0, 𝔽_{q^m})`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section True

end True

section Level

end Level

section Sres

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
  {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e)
  (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
  (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
    Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)
  {q : ℕ} {S : Type} (D : BdryData A K q R0 S) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q)

/-- The residue map at the boundary point `s`. -/
def sres (s : S) : R0 →+* maxUnram A K :=
  bres he hζ hgood (D.P s) ((hDB _).1 (D.mem s))

end Sres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_Cone_ResStab =====
section

/-!
# S4-PD E4S arithmetic ResA, part 1: stabilisers in `π₁^geo` and Kummer characters under conjugation

* `stab_mem_inertia`: an element of `π₁^geo` stabilising a boundary prime `Q` of the pro-chart lies in its inertia group
  (every residue class mod `Q` is represented by a constant, and `π₁^geo` fixes the constants).
* `kchar_conj`: `kchar α (γ τ γ⁻¹) = kchar β τ` when `α = γ β` and `γ` fixes `ζ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Residue

noncomputable section

open CurveCoh GalCover Kummer CP4a
open scoped Pointwise

section Stab

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Decomposition = inertia in `π₁^geo`**: `σ ∈ π₁^geo` with `σ Q = Q` lies in `I(Q)`. -/
theorem stab_mem_inertia {e : ℕ} (he : 0 < e)
    (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
    {Q : Ideal (proChart A K R0)} [Q.IsPrime] [Finite (R0 ⧸ Q.under R0)]
    (hcard : ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d) {σ : Pi1 A K} (hσ : σ ∈ pi1geo A K (p ^ e))
    (hQ : σ • Q = Q) : σ ∈ Q.inertia (Pi1 A K) := by
  refine AddSubgroup.mem_inertia.2 fun x => ?_
  obtain ⟨c, hc, hxc⟩ := exists_const_sub_mem he hζ hcard x
  have hσc : σ • c = c := Subtype.ext ((mem_pi1geo A K _ σ).1 hσ _ (mem_constSub.1 hc))
  have h1 : σ • (x - c) ∈ Q := by
    rw [← hQ]
    exact Ideal.smul_mem_pointwise_smul σ _ Q hxc
  have h2 : σ • x - x = σ • (x - c) - (x - c) := by
    rw [smul_sub, hσc]
    abel
  rw [h2]
  exact Q.sub_mem h1 hxc

end Stab

section Conj

end Conj

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelCls =====
section

/-!
# S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation

With `X₁ := (bdSC j G).X₁` (`= j_! j^* j_* G`) and the injective presentation `0 → X₁ → I → I/X₁ → 0`:

* `cls s := [pbSES s] ∈ H¹(X₁)` for `s : Λ_{P¹} ⟶ I/X₁`; `cls_eq` (`= (mk₀ s) ∘ [injPres]`), `cls_add`;
* `exists_of_cls_eq`: equal classes differ by `t ≫ π`; `relD_congr`: then `Φ₀` agrees;
(`Phi` itself is in `Def_RP_EtCompact_RelPhi`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
/-- **Equal classes differ by a map factoring through `I`.** -/
theorem exists_of_cls_eq (s s₀ : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))
    (h : cls j s = cls j s₀) :
    ∃ t : unitSh Λ (P1 k) ⟶ Injective.under (bdSC j G).X₁,
      s = s₀ + t ≫ cokernel.π (Injective.ι (bdSC j G).X₁) := by
  have h1 := cls_add j s₀ (s - s₀)
  rw [show s₀ + (s - s₀) = s by abel, h] at h1
  have hd : cls j (s - s₀) = 0 :=
    calc cls j (s - s₀) = (cls j s₀ + cls j (s - s₀)) - cls j s₀ := by abel
      _ = cls j s₀ - cls j s₀ := by rw [← h1]
      _ = 0 := sub_self _
  rw [cls_eq] at hd
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (unitSh Λ (P1 k)) (injPres_shortExact (bdSC j G).X₁)
    (Ext.mk₀ (s - s₀)) (zero_add 1) hd
  obtain ⟨t, rfl⟩ := (Ext.mk₀_bijective (unitSh Λ (P1 k)) (Injective.under (bdSC j G).X₁)).2 x₂
  refine ⟨t, ?_⟩
  have ht : s - s₀ = t ≫ cokernel.π (Injective.ι (bdSC j G).X₁) :=
    (Ext.mk₀_bijective _ _).1 (hx₂.symm.trans (Ext.mk₀_comp_mk₀ _ _))
  rw [← ht]
  abel

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtCompact_RelA0a =====
section

/-!
# S4-EtCompact, O9c assembly A7d (RelA0a): (Sq3) via `Φ`, the vertical `α₀`

* `sq3`, `alpha0`, `alpha0_surjective`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (hG : IsLisse Λ G)

variable [IsNoetherianRing A]

omit [IsAlgClosed k] in
theorem alpha0_surjective : Function.Surjective (alpha0 j K hG) := by
  intro m
  let x : (EssSurj.fibRep A K G hG).invariants :=
    ⟨vS Λ j • (m : stalk Λ G (genPt A)), by
      rw [Representation.mem_invariants]
      intro g
      rw [map_smul, (CurveCoh.mem_H0 _ _ _).1 m.2 ⟨g, Subgroup.mem_top g⟩]⟩
  refine ⟨(h0Push j G).symm ((h0EquivPi1 A Λ K G hG).symm x), Subtype.ext ?_⟩
  show Ring.inverse (vS Λ j) • (h0EquivPi1 A Λ K G hG
    (h0Push j G ((h0Push j G).symm ((h0EquivPi1 A Λ K G hG).symm x))) : stalk Λ G (genPt A)) = m
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  show Ring.inverse (vS Λ j) • (vS Λ j • (m : stalk Λ G (genPt A))) = m
  rw [smul_smul, Ring.inverse_mul_cancel _ (vS_isUnit j), one_smul]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_Lefschetz_ShapData =====
section

/-!
# S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover

Generic part (`ShapGen`): two pro-charts with boundary data `D` (of `V`) and `D'` (of `U`), an isomorphism
`f : proChart(V) ≃+* proChart(U)` equivariant along an injective `r : π₁(U) →* π₁(V)` with `r⁻¹(Γ) = Γ_U`, and
"stabiliser in `Γ` ⇒ inertia" on `V`. Then `gπ`, `gxT` (from `D.cover`), `gJ` satisfy the three Shapiro
hypotheses `InertiaLift`, `DCover`, `DDisj` of `CurveCoh_ShapiroCone` for `H = range r`.

Concrete part (`ShapE`): `V = K`, `U = E ⊆ K_U` over `k' = Kc 𝔽_q E`, `f = chartE.symm`, `r = thetaE`:
`thetaE_mem_pi1geo_iff`, `thetaE_injective`, `stab_mem_inertia_K`, the objects `bdPiE`, `bdxE`, `bdJE` and
`shap_inertiaLift`, `shap_dCover`, `shap_dDisj`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section ShapGen

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
variable {A' K' R0' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [CommRing R0'] [Algebra R0' K']
  [Algebra R0' (maxUnram A' K')] [IsScalarTower R0' K' (maxUnram A' K')]

variable {q q' : ℕ} {S T : Type} (D : BdryData A K q R0 S) (D' : BdryData A' K' q' R0' T)
  (f : proChart A K R0 ≃+* proChart A' K' R0')
  (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q) (hD'B : ∀ Q, D'.B Q ↔ IsBdryPrime A' K' R0' Q)

variable (r : Pi1 A' K' →* Pi1 A K) (hf : ∀ σ x, f (r σ • x) = σ • f x) (hr : Function.Injective r) (hgeo : ∀ σ, r σ ∈ pi1geo A K q ↔ σ ∈ pi1geo A' K' q')

include hf hr hgeo in
set_option synthInstance.maxHeartbeats 400000 in
theorem gen_dDisj :
    DDisj (pi1geo A K q) r.range D.inertia (gπ D D' f hDB hD'B) (gxT D D' f hDB hD'B) := by
  intro t t' hπ h g hg hx
  obtain ⟨σ0, hσ0⟩ := MonoidHom.mem_range.1 (h : r.range).2
  have hσΓ : σ0 ∈ pi1geo A' K' q' := by
    rw [← hgeo, hσ0]
    exact Subgroup.mem_subgroupOf.1 h.2
  have hfix : (g : Pi1 A K) • D.P (gπ D D' f hDB hD'B t) = D.P (gπ D D' f hDB hD'B t) :=
    Ideal.inertia_le_stabilizer (M := Pi1 A K) (D.P (gπ D D' f hDB hD'B t)) hg
  have key : (D'.P t).comap f = (σ0 • D'.P t').comap f := by
    rw [comap_smul_equiv f r hf, hσ0, gxT_spec D D' f hDB hD'B t, gxT_spec D D' f hDB hD'B t', hx,
      mul_smul (((h : r.range) : Pi1 A K) * (gxT D D' f hDB hD'B t' : Pi1 A K)) (g : Pi1 A K) (D.P (gπ D D' f hDB hD'B t)),
      mul_smul ((h : r.range) : Pi1 A K) (gxT D D' f hDB hD'B t' : Pi1 A K) ((g : Pi1 A K) • D.P (gπ D D' f hDB hD'B t)),
      hfix, hπ]
  exact (D'.disj t' t σ0 hσΓ (comap_injective_equiv f key)).symm

end ShapGen

section ShapE

end ShapE

end

end Lefschetz
end RamanujanPetersson


end


