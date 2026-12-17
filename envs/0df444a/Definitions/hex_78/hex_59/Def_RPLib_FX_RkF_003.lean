-- Prove2me | Definitions.hex_78.hex_59.Def_RPLib_FX_RkF_003
-- name    : RPLib_FX_RkF_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:17:12.843817+00:00
-- url     : https://prove2.me/theorems/78594c8c-d21f-568f-8492-7b711a5511c5
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 003
-- statement:
--   File 003 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
--   * `S4.Def_RP_EtPi1_Frob`: S4-EtPi1, O7 (part 1): Frobenius elements of `π₁(Spec A)` at closed points
--   * `S4.Def_RP_WeightDrop_PtU`: S4-Degeneration, WD-PtU: Frobenius elements at a point are conjugate (K5, point sums)
--   * `S4.Def_RP_WeightDrop_PtS`: S4-Degeneration, WD-PtS: canonical Lefschetz point sums over `O` (K5, point sums)
--   * `S4.Def_RP_RankinFamily_Pt`: S4-RankinFamily, file Pt: point sums of `(F ⊗ F^∨)^{⊗2a}` dominate one point (K10)
--   * `S4.Def_RP_SpaceFill_A_CnPoly`: S4-SpaceFill-A, file CnPoly: the curves `C_n : y^Q - y = x (x^Q - x)`, `Q = q^n`
--   * `S4.Def_RP_SpaceFill_A_CnPsi`: S4-SpaceFill-A, file CnPsi: the weighted substitution `x ↦ x t^Q`, `y ↦ y t^(Q+1)`
--   * `S4.Def_RP_SpaceFill_A_CnIrr`: S4-SpaceFill-A, file CnIrr: `C_n` is (geometrically) irreducible; its coordinate ring
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_SpaceFill_A_CnDVR`: S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`
--   * `S4.Def_RP_SpaceFill_A_Frob`: S4-SpaceFill-A, file Frob: families of `p^m`-power Frobenius maps
--   * `S4.Def_RP_SpaceFill_A_Const`: S4-SpaceFill-A, file Const: Frobenius elements at points act as powers on constants
--   * `S4.Def_RP_SpaceFill_A_CnDeriv`: S4-SpaceFill-A, file CnDeriv: the curve equation is separable in `y`, and `𝔽_q[x] → B_n` is injective
--   * `S4.Def_RP_SpaceFill_A_NormGen`: S4-SpaceFill-A, file NormGen: a monogenic extension with derivative `-1` is integrally closed
--   * `S4.Def_RP_SpaceFill_A_CnNormal`: S4-SpaceFill-A, file CnNormal: **`C_n` is normal** (`cnNormal : CnNormalStmt Fq`)
--   * `S4.Def_RP_SpaceFill_A_Points`: S4-SpaceFill-A, file Points: points of level `r` on `C_r` and their Frobenius elements
--   * `S4.Def_RP_RankinFamily_Chart`: S4-RankinFamily, file Chart: the space-filling curve `C_r` as a function-field chart (K10)
--   * `S4.Def_RP_RankinFamily_ChartF`: S4-RankinFamily, file ChartF: Frobenius points and the tower on the two charts of `C_r` (K10)
--   * `S4.Def_RP_RankinFamily_OmegaChg`: S4-RankinFamily, file OmegaChg: changing the field of a Frobenius point (K10)
--   * `S4.Def_RP_RankinFamily_A2`: S4-RankinFamily, file A2: `G` is pure of weight 1 on `A²` (K10)
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_b6.hex_2d.Def_RPLib_FX_EtArithC2_005

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 003

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_PtPro`: S4-Lefschetz, L5c3a: Frobenius elements of `π₁(U)` at points (compactness)
* `S4.Def_RP_EtPi1_Frob`: S4-EtPi1, O7 (part 1): Frobenius elements of `π₁(Spec A)` at closed points
* `S4.Def_RP_WeightDrop_PtU`: S4-Degeneration, WD-PtU: Frobenius elements at a point are conjugate (K5, point sums)
* `S4.Def_RP_WeightDrop_PtS`: S4-Degeneration, WD-PtS: canonical Lefschetz point sums over `O` (K5, point sums)
* `S4.Def_RP_RankinFamily_Pt`: S4-RankinFamily, file Pt: point sums of `(F ⊗ F^∨)^{⊗2a}` dominate one point (K10)
* `S4.Def_RP_SpaceFill_A_CnPoly`: S4-SpaceFill-A, file CnPoly: the curves `C_n : y^Q - y = x (x^Q - x)`, `Q = q^n`
* `S4.Def_RP_SpaceFill_A_CnPsi`: S4-SpaceFill-A, file CnPsi: the weighted substitution `x ↦ x t^Q`, `y ↦ y t^(Q+1)`
* `S4.Def_RP_SpaceFill_A_CnIrr`: S4-SpaceFill-A, file CnIrr: `C_n` is (geometrically) irreducible; its coordinate ring
* `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
* `S4.Def_RP_SpaceFill_A_CnDVR`: S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`
* `S4.Def_RP_SpaceFill_A_Frob`: S4-SpaceFill-A, file Frob: families of `p^m`-power Frobenius maps
* `S4.Def_RP_SpaceFill_A_Const`: S4-SpaceFill-A, file Const: Frobenius elements at points act as powers on constants
* `S4.Def_RP_SpaceFill_A_CnDeriv`: S4-SpaceFill-A, file CnDeriv: the curve equation is separable in `y`, and `𝔽_q[x] → B_n` is injective
* `S4.Def_RP_SpaceFill_A_NormGen`: S4-SpaceFill-A, file NormGen: a monogenic extension with derivative `-1` is integrally closed
* `S4.Def_RP_SpaceFill_A_CnNormal`: S4-SpaceFill-A, file CnNormal: **`C_n` is normal** (`cnNormal : CnNormalStmt Fq`)
* `S4.Def_RP_SpaceFill_A_Points`: S4-SpaceFill-A, file Points: points of level `r` on `C_r` and their Frobenius elements
* `S4.Def_RP_RankinFamily_Chart`: S4-RankinFamily, file Chart: the space-filling curve `C_r` as a function-field chart (K10)
* `S4.Def_RP_RankinFamily_ChartF`: S4-RankinFamily, file ChartF: Frobenius points and the tower on the two charts of `C_r` (K10)
* `S4.Def_RP_RankinFamily_OmegaChg`: S4-RankinFamily, file OmegaChg: changing the field of a Frobenius point (K10)
* `S4.Def_RP_RankinFamily_A2`: S4-RankinFamily, file A2: `G` is pure of weight 1 on `A²` (K10)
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

/-- **Every point has a Frobenius element.** -/
theorem exists_isFrobPt {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : Ω →+* Ω) (u : A →+* Ω)
    (hu : ∀ a, Fr (u a) = u a) (hfin : (Set.range u).Finite) : ∃ F : Pi1 A K, IsFrobPt A K Fr u F := by
  haveI := faithfulSMul_proChart A K
  obtain ⟨w, hw⟩ := exists_hom_extend (B := proChart A K A) u
  have hwa : ∀ a, w (algebraMap A _ a) = u a := fun a => RingHom.congr_fun hw a
  obtain ⟨F, hF⟩ := exists_frob_pro A K Fr w (fun a => by rw [hwa, hu]) (by rw [hw]; exact hfin)
  exact ⟨F, w, hw, hF⟩

end PtPro

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_Frob =====
section

/-!
# S4-EtPi1, O7 (part 1): Frobenius elements of `π₁(Spec A)` at closed points

`A` a noetherian integrally closed domain, `K = Frac A`, `B = proChart A K A` the integral closure of `A` in `K_U`.

* `inertia_proChart_eq_bot`: every inertia group of `π₁ = Gal(K_U/K)` at a prime `M` of `B` is trivial (restrict to
  the finite unramified Galois levels `L ∈ unramSet A K`, which exhaust `K_U`);
* `IsFrobAt σ M P`: `σ • b ≡ b ^ #(A/P) (mod M)` for all `b`;
* `exists_isFrobAt`: at a maximal `P` with finite residue field and any prime `M` over it a Frobenius exists
  (`Lefschetz.exists_frob_pro` with `Ω = (B/M)^alg` and the `#(A/P)`-power Frobenius of `Ω`);
* `isFrobAt_unique`: it is unique (trivial inertia), `frobAt P M`;
* `isFrobAt_smul`, `frobAt_smul`: `Frob_{τM} = τ Frob_M τ⁻¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise

namespace RamanujanPetersson
namespace EtPi1

open CurveCoh GalCover Lefschetz

noncomputable section

section Frob

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- **Inertia in `π₁(Spec A)` is trivial** at every prime of the pro-chart. -/
theorem inertia_proChart_eq_bot (M : Ideal (proChart A K A)) [M.IsPrime] : M.inertia (Pi1 A K) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun τ hτ => ?_
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite A K {(x : AlgebraicClosure K)}
    (fun y hy => by rw [Finset.mem_singleton] at hy; exact hy ▸ x.2)
  have hLU : L ≤ maxUnram A K :=
    le_iSup (fun L : unramSet A K => (L : IntermediateField K (AlgebraicClosure K))) ⟨L, hL⟩
  have : FiniteDimensional K L := hL.1
  have : IsGalois K L := hL.2.1
  have hxL : (x : AlgebraicClosure K) ∈ L :=
    hle (IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 (Finset.mem_singleton_self _)))
  have hQ : (M.comap (jPt A K hLU)).IsPrime := Ideal.comap_isPrime _ _
  have hres : resPt A K hLU τ ∈ (M.comap (jPt A K hLU)).inertia (L ≃ₐ[K] L) := fun b =>
    Ideal.mem_comap.2 (by rw [map_sub, jPt_smul]; exact hτ (jPt A K hLU b))
  rw [hL.2.2 _ hQ, Subgroup.mem_bot] at hres
  have h := resPt_apply A K hLU τ ⟨x, hxL⟩
  rw [hres, AlgEquiv.one_apply] at h
  apply Subtype.ext
  exact h.symm

end Frob

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_PtU =====
section

/-!
# S4-Degeneration, WD-PtU: Frobenius elements at a point are conjugate (K5, point sums)

`σ` acts as the `Q`-power map modulo a prime `M` of the pro-chart (**`IsFrobPow`**); such `σ` is unique
(**`IsFrobPow.unique`**, inertia is trivial), and two elements acting as the `Q`-power map through points
`w, w' : proChart → Ω` over the same `u : A → Ω` are conjugate (**`exists_conj_of_frob`**), so they have the same
traces in every representation (**`trace_conj_inv`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open CurveCoh GalCover Lefschetz

section PtU

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- `σ` acts as the `Q`-power map modulo `M`. -/
def IsFrobPow (σ : Pi1 A K) (M : Ideal (proChart A K A)) (Q : ℕ) : Prop :=
  ∀ b : proChart A K A, σ • b - b ^ Q ∈ M

/-- `Q`-power Frobenius elements at a prime are unique (inertia is trivial). -/
theorem IsFrobPow.unique {M : Ideal (proChart A K A)} [M.IsPrime] {Q : ℕ} {σ σ' : Pi1 A K}
    (h : IsFrobPow σ M Q) (h' : IsFrobPow σ' M Q) : σ = σ' := by
  have hmem : σ * σ'⁻¹ ∈ M.inertia (Pi1 A K) := fun b => by
    have e := M.sub_mem (h (σ'⁻¹ • b)) (h' (σ'⁻¹ • b))
    rwa [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at e
  rw [EtPi1.inertia_proChart_eq_bot A K M, Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem

theorem IsFrobPow.conj {M : Ideal (proChart A K A)} {Q : ℕ} {σ : Pi1 A K} (h : IsFrobPow σ M Q)
    (τ : Pi1 A K) : IsFrobPow (τ * σ * τ⁻¹) (τ • M) Q := fun b => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, smul_pow', mul_smul] using h (τ⁻¹ • b)

theorem isFrobPow_ker {Ω : Type} [Field Ω] {Q : ℕ} (w : proChart A K A →+* Ω) {σ : Pi1 A K}
    (hw : ∀ b, w (σ • b) = w b ^ Q) : IsFrobPow σ (RingHom.ker w) Q := fun b => by
  rw [RingHom.mem_ker, map_sub, map_pow, hw, sub_self]

/-- Traces of `ρ(σ⁻¹)` are conjugation invariant. -/
theorem trace_conj_inv {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] {G : Type} [Group G] (ρ : Representation R G M) (σ τ : G) :
    LinearMap.trace R M (ρ (τ * σ * τ⁻¹)⁻¹) = LinearMap.trace R M (ρ σ⁻¹) := by
  rw [show (τ * σ * τ⁻¹)⁻¹ = τ * σ⁻¹ * τ⁻¹ by group, map_mul, LinearMap.trace_mul_comm, ← map_mul,
    ← mul_assoc, inv_mul_cancel, one_mul]

variable [IsDomain A] [IsIntegrallyClosed A] [IsFractionRing A K]

/-- **Frobenii at the same point are conjugate.** -/
theorem exists_conj_of_frob {Ω : Type} [Field Ω] {Q : ℕ} (w w' : proChart A K A →+* Ω)
    (hww : w.comp (algebraMap A _) = w'.comp (algebraMap A _)) {σ σ' : Pi1 A K}
    (hw : ∀ b, w (σ • b) = w b ^ Q) (hw' : ∀ b, w' (σ' • b) = w' b ^ Q) :
    ∃ τ : Pi1 A K, σ' = τ * σ * τ⁻¹ := by
  haveI := RingHom.ker_isPrime w
  haveI := RingHom.ker_isPrime w'
  have hu : (RingHom.ker w).under A = (RingHom.ker w').under A := by
    show (RingHom.ker w).comap (algebraMap A _) = (RingHom.ker w').comap (algebraMap A _)
    rw [RingHom.comap_ker, RingHom.comap_ker, hww]
  obtain ⟨τ, hτ⟩ := CP4a.exists_smul_of_under_eq' (R0 := A) (RingHom.ker w) (RingHom.ker w') hu
  refine ⟨τ, IsFrobPow.unique (M := RingHom.ker w') (isFrobPow_ker w' hw') ?_⟩
  rw [hτ]
  exact (isFrobPow_ker w hw).conj τ

end PtU

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_PtS =====
section

/-!
# S4-Degeneration, WD-PtS: canonical Lefschetz point sums over `O` (K5, point sums)

With `Ω = K̄`, the points `U(𝔽_{q^m})` are `ptSet m ⊂ Hom(Rfin, K̄)` and `frU m u` is a chosen Frobenius at `u`.
`ptN F m = Σ_{u ∈ U(𝔽_{q^m})} Tr(F0inf F (frU m u)⁻¹) ∈ O` reduces at every level to a point sum for every auxiliary
degree (**`isPtSumO_ptN`**), hence equals the Lefschetz number `Ninf m` of the cone (**`Ninf_eq_ptN`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue Lefschetz

section PtS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- The points `U(𝔽_{q^m})` as `𝔽_q`-embeddings `Rfin → K̄` fixed by the `q^m`-power map. -/
def ptSet (m : ℕ) : Set (Rfin Fq K →+* AlgebraicClosure K) :=
  {u | u.comp (algebraMap Fq (Rfin Fq K)) = algebraMap Fq (AlgebraicClosure K) ∧
    ∀ a, u a ^ (Fintype.card Fq ^ m) = u a}

/-- `σ` acts as the `q^m`-power map through a point of the pro-chart over `u`. -/
def IsFrobPt (m : ℕ) (u : Rfin Fq K →+* AlgebraicClosure K) (σ : Pi1 (Rfin Fq K) K) : Prop :=
  ∃ w : proChart (Rfin Fq K) K (Rfin Fq K) →+* AlgebraicClosure K, w.comp (algebraMap (Rfin Fq K) _) = u ∧
    ∀ b, w (σ • b) = w b ^ (Fintype.card Fq ^ m)

open Classical in
/-- A chosen Frobenius at `u` (`1` if there is none). -/
def frU (m : ℕ) (u : Rfin Fq K →+* AlgebraicClosure K) : Pi1 (Rfin Fq K) K :=
  if h : ∃ σ, IsFrobPt Fq K m u σ then h.choose else 1

theorem isFrobPt_frU {m : ℕ} {u : Rfin Fq K →+* AlgebraicClosure K} {σ : Pi1 (Rfin Fq K) K}
    (h : IsFrobPt Fq K m u σ) : IsFrobPt Fq K m u (frU Fq K m u) := by
  have hex : ∃ σ, IsFrobPt Fq K m u σ := ⟨σ, h⟩
  rw [frU, dif_pos hex]
  exact hex.choose_spec

/-- Frobenii at the same point are conjugate. -/
theorem IsFrobPt.exists_conj {m : ℕ} {u : Rfin Fq K →+* AlgebraicClosure K} {σ σ' : Pi1 (Rfin Fq K) K}
    (h : IsFrobPt Fq K m u σ) (h' : IsFrobPt Fq K m u σ') : ∃ τ, σ' = τ * σ * τ⁻¹ := by
  obtain ⟨w, hw1, hw2⟩ := h
  obtain ⟨w', hw1', hw2'⟩ := h'
  exact exists_conj_of_frob w w' (hw1.trans hw1'.symm) hw2 hw2'

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq in
theorem frK_apply (m : ℕ) (z : AlgebraicClosure K) :
    iterateFrobenius (AlgebraicClosure K) p (e * m) z = z ^ (Fintype.card Fq ^ m) := by
  rw [iterateFrobenius_def, hq, pow_mul]

include hq in
theorem ptSet_finite {m : ℕ} (hm : 0 < m) : (ptSet Fq K m).Finite := by
  refine (finite_ptSet Fq K hm (iterateFrobenius (AlgebraicClosure K) p (e * m)) (frK_apply Fq K hq m)
    (algebraMap Fq (AlgebraicClosure K))).subset ?_
  rintro u ⟨h1, h2⟩
  exact ⟨h1, RingHom.ext fun a => by rw [RingHom.comp_apply, frK_apply Fq K hq, h2 a]⟩

/-- `kStar r ⊂ K̄`. -/
def ιKS (r : ℕ) : kStar (Rfin Fq K) K hq r →+* AlgebraicClosure K :=
  (maxUnram (Rfin Fq K) K).val.toRingHom.comp (kStar (Rfin Fq K) K hq r).subtype

theorem ιKS_comp (r : ℕ) : (ιKS Fq K hq r).comp (algebraMap Fq (kStar (Rfin Fq K) K hq r)) =
    algebraMap Fq (AlgebraicClosure K) := by
  refine RingHom.ext fun c => ?_
  show (((algebraMap Fq (kStar (Rfin Fq K) K hq r) c : kStar (Rfin Fq K) K hq r) : maxUnram (Rfin Fq K) K) :
    AlgebraicClosure K) = _
  rw [kStar_algebraMap_val, IsScalarTower.algebraMap_apply Fq K (AlgebraicClosure K)]
  rfl

include hq he in
/-- Every point of `U(𝔽_{q^m})` has a Frobenius. -/
theorem exists_isFrobPt {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ}
    (hm : 0 < m) {u : Rfin Fq K →+* AlgebraicClosure K} (hu : u ∈ ptSet Fq K m) : ∃ σ, IsFrobPt Fq K m u σ := by
  have hQ : 1 < p ^ (e * 1) := by
    rw [mul_one]; exact Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨S, Fu, hS, hFu⟩ := exists_ptData Fq K hq hQ hφ hm (iterateFrobenius (AlgebraicClosure K) p (e * m))
    (frK_apply Fq K hq m) (ιKS Fq K hq 1)
  have huS : u ∈ S := by
    rw [hS, ιKS_comp]
    exact ⟨hu.1, RingHom.ext fun a => by rw [RingHom.comp_apply, frK_apply Fq K hq, hu.2 a]⟩
  obtain ⟨w, hw1, hw2, -⟩ := hFu u huS
  exact ⟨Fu u, w, hw1, fun b => by rw [hw2, frK_apply Fq K hq]⟩

end PtS

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_Pt =====
section

/-!
# S4-RankinFamily, file Pt: point sums of `(F ⊗ F^∨)^{⊗2a}` dominate one point (K10)

`PosTr F ι'`: at every Frobenius `σ` of every point of `U(𝔽_{q^m})`, the trace `ι'(tr F(σ⁻¹)) · ι'(tr F(σ))` of
`F ⊗ F^∨` is real and `≥ 0` (Katz p.22, K8b of S4-Degeneration). Then the canonical point sum of
`(F ⊗ F^∨)^{⊗2a}` in degree `m` is `≥` the contribution of any one point `u0` of degree `d0 ∣ m`
(**`le_ptN_adPow`**), and `≥ 0` (**`ptN_adPow_nonneg`**). Frobenius at `u0` in degree `d0 k` is `σ0^k`
(`isFrobPt_pow`, `mem_ptSet_mul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Matrix ComplexOrder

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh Lefschetz WeightDrop

section Conj

end Conj

section Pt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

theorem isFrobPt_pow {m : ℕ} {u : Rfin Fq K →+* AlgebraicClosure K} {σ : Pi1 (Rfin Fq K) K}
    (h : IsFrobPt Fq K m u σ) (k : ℕ) : IsFrobPt Fq K (m * k) u (σ ^ k) := by
  obtain ⟨w, hw1, hw2⟩ := h
  refine ⟨w, hw1, fun b => ?_⟩
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul, ih, hw2, ← pow_mul, ← pow_add]
    congr 2
    ring

theorem mem_ptSet_mul {m : ℕ} {u : Rfin Fq K →+* AlgebraicClosure K} (hu : u ∈ ptSet Fq K m) (k : ℕ) :
    u ∈ ptSet Fq K (m * k) := by
  refine ⟨hu.1, fun a => ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hu.2 a]

end Pt

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_SpaceFill_A_CnPoly =====
section

/-!
# S4-SpaceFill-A, file CnPoly: the curves `C_n : y^Q - y = x (x^Q - x)`, `Q = q^n`

In `K0[X][X]` the outer variable `X` is `y` and the inner `C X` is `x` (as S4-EtArith-B1's `iotaA2_X`,
`iotaA2_CX`).
* `Fpoly K0 Q = y^Q - (y + (x^(Q+1) - x^2))`: monic of `y`-degree `Q` for `Q ≥ 2`;
* `map_Fpoly_eq_zero`: every point with `x^Q = x`, `y^Q = y` lies on the curve;
* `QCn Fq n = q^n`, `FCn Fq n = Fpoly Fq (q^n)`, `FCn_zero`, `two_le_QCn`, `map_FCn_eq_zero`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

section Poly

variable (K0 : Type) [Field K0] (Q : ℕ)

/-- `y^Q - (y + (x^(Q+1) - x^2))` with `y = X` (outer), `x = C X` (inner). -/
def Fpoly : K0[X][X] := X ^ Q - (X + C (X ^ (Q + 1) - X ^ 2))

theorem natDegree_lowFpoly : (X + C (X ^ (Q + 1) - X ^ 2) : K0[X][X]).natDegree = 1 :=
  natDegree_X_add_C _

theorem monic_Fpoly (hQ : 2 ≤ Q) : (Fpoly K0 Q).Monic := by
  refine monic_X_pow_sub ?_
  rw [degree_X_add_C]
  exact_mod_cast (by omega : 1 < Q)

theorem natDegree_Fpoly (hQ : 2 ≤ Q) : (Fpoly K0 Q).natDegree = Q := by
  rw [Fpoly, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow, natDegree_lowFpoly]
  omega

/-- **Points with `x^Q = x` and `y^Q = y` lie on the curve.** -/
theorem map_Fpoly_eq_zero {R : Type} [CommRing R] (u : K0[X][X] →+* R) (hx : u (C X) ^ Q = u (C X))
    (hy : u X ^ Q = u X) : u (Fpoly K0 Q) = 0 := by
  simp only [Fpoly, map_sub, map_add, map_pow]
  rw [hy, pow_succ (u (C X)) Q, hx]
  ring

end Poly

section Curve

variable (Fq : Type) [Field Fq] [Fintype Fq]

/-- `Q = q ^ n`. -/
def QCn (n : ℕ) : ℕ := Fintype.card Fq ^ n

/-- The equation of `C_n : y^(q^n) - y = x (x^(q^n) - x)`. -/
def FCn (n : ℕ) : Fq[X][X] := Fpoly Fq (QCn Fq n)

theorem two_le_QCn {n : ℕ} (hn : 0 < n) : 2 ≤ QCn Fq n :=
  Nat.one_lt_pow hn.ne' Fintype.one_lt_card

theorem QCn_pos (n : ℕ) : 0 < QCn Fq n := pow_pos Fintype.card_pos n

/-- For `n = 0` the equation degenerates to `0`. -/
theorem FCn_zero : FCn Fq 0 = 0 := by
  simp only [FCn, Fpoly, QCn, pow_zero, pow_one, one_add_one_eq_two, sub_self, map_zero, add_zero]

theorem map_FCn_eq_zero {n : ℕ} {R : Type} [CommRing R] (u : Fq[X][X] →+* R)
    (hx : u (C X) ^ QCn Fq n = u (C X)) (hy : u X ^ QCn Fq n = u X) : u (FCn Fq n) = 0 :=
  map_Fpoly_eq_zero Fq _ u hx hy

end Curve

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_CnPsi =====
section

/-!
# S4-SpaceFill-A, file CnPsi: the weighted substitution `x ↦ x t^Q`, `y ↦ y t^(Q+1)`

`wtSub K0 Q : K0[X][X] →+* K0[X][X][X]`, where the new variable `t` is the outermost `X`.
* `wtSub_monomial`: `x^i y^j ↦ x^i y^j t^(Q i + (Q+1) j)`;
* **`coeff3_wtSub`**: `[t^m][y^j][x^i] (wtSub P) = if Q i + (Q+1) j = m then [y^j][x^i] P else 0`;
* `wtSub_Fpoly`: explicit image of the curve equation, of `t`-degree `≤ Q(Q+1)` with top coefficient
  `y^Q - x^(Q+1)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

section Psi

variable (K0 : Type) [Field K0] (Q : ℕ)

/-- `x ↦ x t^Q` on the inner variable. -/
def wtSub0 : K0[X] →+* K0[X][X][X] :=
  eval₂RingHom (R := K0) (S := K0[X][X][X])
    ((C : K0[X][X] →+* K0[X][X][X]).comp ((C : K0[X] →+* K0[X][X]).comp (C : K0 →+* K0[X])))
    (C (C X) * X ^ Q)

/-- `x ↦ x t^Q`, `y ↦ y t^(Q+1)`. -/
def wtSub : K0[X][X] →+* K0[X][X][X] := 
  eval₂RingHom (R := K0[X]) (S := K0[X][X][X]) (wtSub0 K0 Q) (C X * X ^ (Q + 1))

theorem wtSub0_C (c : K0) : wtSub0 K0 Q (C c) = C (C (C c)) := by
  rw [wtSub0, coe_eval₂RingHom, eval₂_C]
  rfl

theorem wtSub0_X : wtSub0 K0 Q X = C (C X) * X ^ Q := by
  rw [wtSub0, coe_eval₂RingHom, eval₂_X]

theorem wtSub_C (g : K0[X]) : wtSub K0 Q (C g) = wtSub0 K0 Q g := by
  rw [wtSub, coe_eval₂RingHom, eval₂_C]

theorem wtSub_X : wtSub K0 Q X = C X * X ^ (Q + 1) := by
  rw [wtSub, coe_eval₂RingHom, eval₂_X]

/-- `x^i y^j ↦ x^i y^j t^(Q i + (Q+1) j)`. -/
theorem wtSub_monomial (j i : ℕ) (c : K0) :
    wtSub K0 Q (monomial j (monomial i c)) =
      monomial (Q * i + (Q + 1) * j) (monomial j (monomial i c)) := by
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, wtSub_C, wtSub_X, wtSub0_C, wtSub0_X]
  ring

theorem coeff3_monomial (n m : ℕ) (M : K0[X][X]) (j i : ℕ) :
    (((monomial n M : K0[X][X][X]).coeff m).coeff j).coeff i =
      if n = m then (M.coeff j).coeff i else 0 := by
  rw [coeff_monomial]
  split_ifs <;> simp

theorem coeff3_wtSub_monomial (j0 i0 : ℕ) (c : K0) (m j i : ℕ) :
    (((wtSub K0 Q (monomial j0 (monomial i0 c))).coeff m).coeff j).coeff i =
      if Q * i + (Q + 1) * j = m then ((monomial j0 (monomial i0 c) : K0[X][X]).coeff j).coeff i
      else 0 := by
  rw [wtSub_monomial, coeff3_monomial]
  by_cases hji : j0 = j ∧ i0 = i
  · obtain ⟨rfl, rfl⟩ := hji
    rfl
  · have h0 : ((monomial j0 (monomial i0 c) : K0[X][X]).coeff j).coeff i = 0 := by
      rw [coeff_monomial]
      split_ifs with h1
      · rw [coeff_monomial, if_neg (fun h2 => hji ⟨h1, h2⟩)]
      · rw [coeff_zero]
    rw [h0]
    simp only [ite_self]

/-- **Triple-coefficient formula** for the weighted substitution. -/
theorem coeff3_wtSub (P : K0[X][X]) (m j i : ℕ) :
    (((wtSub K0 Q P).coeff m).coeff j).coeff i =
      if Q * i + (Q + 1) * j = m then (P.coeff j).coeff i else 0 := by
  induction P using Polynomial.induction_on' with
  | add P R hP hR =>
    simp only [map_add, coeff_add, hP, hR]
    split_ifs <;> simp
  | monomial j0 g =>
    induction g using Polynomial.induction_on' with
    | add g1 g2 h1 h2 =>
      simp only [map_add, coeff_add, h1, h2]
      split_ifs <;> simp
    | monomial i0 c => exact coeff3_wtSub_monomial K0 Q j0 i0 c m j i

theorem wtSub_Fpoly : wtSub K0 Q (Fpoly K0 Q) =
    C (X ^ Q - C (X ^ (Q + 1))) * X ^ (Q * (Q + 1)) - C X * X ^ (Q + 1) + C (C (X ^ 2)) * X ^ (2 * Q) := by
  simp only [Fpoly, map_sub, map_add, map_pow, wtSub_X, wtSub_C, wtSub0_X]
  ring

theorem natDegree_wtSub_Fpoly_le (hQ : 2 ≤ Q) : (wtSub K0 Q (Fpoly K0 Q)).natDegree ≤ Q * (Q + 1) := by
  have h1 : Q + 1 ≤ Q * (Q + 1) := Nat.le_mul_of_pos_left (Q + 1) (by omega)
  have h2 : 2 * Q ≤ Q * (Q + 1) := by
    rw [mul_comm 2 Q]
    exact Nat.mul_le_mul_left Q (by omega)
  rw [wtSub_Fpoly]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact natDegree_C_mul_X_pow_le _ _
  · exact (natDegree_C_mul_X_pow_le _ _).trans h1
  · exact (natDegree_C_mul_X_pow_le _ _).trans h2

theorem coeff_wtSub_Fpoly_top (hQ : 2 ≤ Q) :
    (wtSub K0 Q (Fpoly K0 Q)).coeff (Q * (Q + 1)) = X ^ Q - C (X ^ (Q + 1)) := by
  have h1 : Q * (Q + 1) ≠ Q + 1 :=
    (lt_of_lt_of_le (by omega : Q + 1 < 2 * (Q + 1)) (Nat.mul_le_mul_right (Q + 1) hQ)).ne'
  have h2 : Q * (Q + 1) ≠ 2 * Q :=
    (lt_of_lt_of_le (by omega : 2 * Q < Q * 3) (Nat.mul_le_mul_left Q (by omega : 3 ≤ Q + 1))).ne'
  rw [wtSub_Fpoly, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    if_pos rfl, if_neg h1, if_neg h2, sub_zero, add_zero]

end Psi

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_CnIrr =====
section

/-!
# S4-SpaceFill-A, file CnIrr: `C_n` is (geometrically) irreducible; its coordinate ring

* `wt_eq_iff`, `coeff_wtSub_top`: for monic `G` of `y`-degree `a < Q` the top `t`-coefficient of `wtSub G`
  is `y^a`, in degree `(Q+1) a`;
* `no_monic_factor`, **`irreducible_Fpoly`**: `Fpoly K0 Q` is irreducible over every field `K0`.
  A splitting `F = G H` into monic factors of `y`-degrees `a, b > 0` would give
  `deg_t wtSub F = (Q+1)(a+b)` and top coefficient `y^a y^b = y^Q`, but the top coefficient is
  `y^Q - x^(Q+1)`. Over `K0 = 𝔽̄_q` this is geometric irreducibility;
* `prime_FCn`, instance `isPrime_spanFCn` (all `n`), `BCn Fq n` (a domain) and `LCn Fq n`;
* `liftB`: a point of `A²` killing `FCn` is a point of `C_n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

theorem wt_eq_iff {Q a i j : ℕ} (hQ : 0 < Q) (ha : a < Q) :
    Q * i + (Q + 1) * j = (Q + 1) * a ↔ j = a ∧ i = 0 := by
  constructor
  · intro h
    have hja : j ≤ a := by
      by_contra hlt
      push Not at hlt
      have h1 : (Q + 1) * (a + 1) ≤ (Q + 1) * j := Nat.mul_le_mul_left (Q + 1) hlt
      have h2 : (Q + 1) * j ≤ Q * i + (Q + 1) * j := Nat.le_add_left _ _
      rw [h] at h2
      have h3 : (Q + 1) * (a + 1) = (Q + 1) * a + (Q + 1) := by ring
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hja
    have hQd : Q * i = Q * d + d := by
      have h4 : (Q + 1) * (j + d) = (Q + 1) * j + (Q * d + d) := by ring
      omega
    have hdvd : Q ∣ d := (Nat.dvd_add_right (Nat.dvd_mul_right Q d)).1 ⟨i, hQd.symm⟩
    have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    subst hd0
    refine ⟨by omega, ?_⟩
    have h5 : Q * i = 0 := by omega
    exact (mul_eq_zero.1 h5).resolve_left hQ.ne'
  · rintro ⟨rfl, rfl⟩
    rw [mul_zero, zero_add]

/-- The top `t`-coefficient of `wtSub G` for monic `G` of `y`-degree `< Q` is `y ^ deg G`. -/
theorem coeff_wtSub_top (K0 : Type) [Field K0] (Q : ℕ) {G : K0[X][X]} (hG : G.Monic) (hQ : 0 < Q)
    (ha : G.natDegree < Q) : (wtSub K0 Q G).coeff ((Q + 1) * G.natDegree) = X ^ G.natDegree := by
  ext j i
  rw [coeff3_wtSub, coeff_X_pow]
  by_cases hw : Q * i + (Q + 1) * j = (Q + 1) * G.natDegree
  · obtain ⟨hj, hi⟩ := (wt_eq_iff hQ ha).1 hw
    subst hj hi
    rw [if_pos hw, if_pos rfl, hG.coeff_natDegree]
  · rw [if_neg hw]
    by_cases hj : j = G.natDegree
    · have hi : i ≠ 0 := fun hi => hw ((wt_eq_iff hQ ha).2 ⟨hj, hi⟩)
      rw [if_pos hj, ← C_1, coeff_C, if_neg hi]
    · rw [if_neg hj, coeff_zero]

theorem no_monic_factor (K0 : Type) [Field K0] (Q : ℕ) (hQ : 2 ≤ Q) {f g : K0[X][X]} (hf : f.Monic)
    (hg : g.Monic) (hfg : f * g = Fpoly K0 Q) (hf0 : f.natDegree ≠ 0) (hg0 : g.natDegree ≠ 0) : False := by
  have hdeg : f.natDegree + g.natDegree = Q := by
    rw [← hf.natDegree_mul hg, hfg, natDegree_Fpoly K0 Q hQ]
  have hQ0 : 0 < Q := by omega
  have htf := coeff_wtSub_top K0 Q hf hQ0 (by omega)
  have htg := coeff_wtSub_top K0 Q hg hQ0 (by omega)
  have hXf : (X ^ f.natDegree : K0[X][X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hXg : (X ^ g.natDegree : K0[X][X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hnf : (Q + 1) * f.natDegree ≤ (wtSub K0 Q f).natDegree :=
    le_natDegree_of_ne_zero (by rw [htf]; exact hXf)
  have hng : (Q + 1) * g.natDegree ≤ (wtSub K0 Q g).natDegree :=
    le_natDegree_of_ne_zero (by rw [htg]; exact hXg)
  have hf1 : wtSub K0 Q f ≠ 0 := fun h => hXf (by rw [← htf, h, coeff_zero])
  have hg1 : wtSub K0 Q g ≠ 0 := fun h => hXg (by rw [← htg, h, coeff_zero])
  have hle := natDegree_wtSub_Fpoly_le K0 Q hQ
  have hmul : (wtSub K0 Q (Fpoly K0 Q)).natDegree =
      (wtSub K0 Q f).natDegree + (wtSub K0 Q g).natDegree := by
    rw [← hfg, map_mul, natDegree_mul hf1 hg1]
  have hsum : (Q + 1) * f.natDegree + (Q + 1) * g.natDegree = Q * (Q + 1) := by
    rw [← mul_add, hdeg]
    ring
  have hdf : (wtSub K0 Q f).natDegree = (Q + 1) * f.natDegree := by omega
  have hdg : (wtSub K0 Q g).natDegree = (Q + 1) * g.natDegree := by omega
  have htop : (wtSub K0 Q (Fpoly K0 Q)).coeff (Q * (Q + 1)) = X ^ Q := by
    rw [← hsum, ← hdf, ← hdg, ← hfg, map_mul, coeff_mul_degree_add_degree, leadingCoeff, leadingCoeff, hdf, hdg,
      htf, htg, ← pow_add, hdeg]
  have hexp := coeff_wtSub_Fpoly_top K0 Q hQ
  rw [htop] at hexp
  have hC : C (X ^ (Q + 1) : K0[X]) = 0 := sub_eq_self.1 hexp.symm
  exact pow_ne_zero _ X_ne_zero (C_eq_zero.1 hC)

/-- **`y^Q - y - x(x^Q - x)` is irreducible over every field** (`Q ≥ 2`). -/
theorem irreducible_Fpoly (K0 : Type) [Field K0] (Q : ℕ) (hQ : 2 ≤ Q) : Irreducible (Fpoly K0 Q) := by
  have hm := monic_Fpoly K0 Q hQ
  rw [hm.irreducible_iff_natDegree]
  refine ⟨fun h => ?_, fun f g hf hg hfg => ?_⟩
  · have h1 := congrArg natDegree h
    rw [natDegree_Fpoly K0 Q hQ, natDegree_one] at h1
    omega
  · by_contra hcon
    push Not at hcon
    exact no_monic_factor K0 Q hQ hf hg hfg hcon.1 hcon.2

section Curve

variable (Fq : Type) [Field Fq] [Fintype Fq]

theorem irreducible_FCn {n : ℕ} (hn : 0 < n) : Irreducible (FCn Fq n) :=
  irreducible_Fpoly Fq _ (two_le_QCn Fq hn)

theorem FCn_ne_zero {n : ℕ} (hn : 0 < n) : FCn Fq n ≠ 0 := (irreducible_FCn Fq hn).ne_zero

theorem prime_FCn {n : ℕ} (hn : 0 < n) : Prime (FCn Fq n) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.1 (irreducible_FCn Fq hn)

/-- `(FCn)` is prime for every `n` (for `n = 0` it is the zero ideal of a domain). -/
instance isPrime_spanFCn (n : ℕ) : (Ideal.span {FCn Fq n}).IsPrime := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [FCn_zero, Ideal.span_singleton_eq_bot.2 rfl]
    exact Ideal.isPrime_bot
  · exact (Ideal.span_singleton_prime (FCn_ne_zero Fq hn)).2 (prime_FCn Fq hn)

/-- The coordinate ring of `C_n`. -/
abbrev BCn (n : ℕ) : Type := Fq[X][X] ⧸ Ideal.span {FCn Fq n}

/-- The function field of `C_n`. -/
abbrev LCn (n : ℕ) : Type := FractionRing (BCn Fq n)

/-- A point of `A²` killing `FCn` factors through `C_n`. -/
def liftB {n : ℕ} {R : Type} [CommRing R] (u : Fq[X][X] →+* R) (hu : u (FCn Fq n) = 0) :
    BCn Fq n →+* R :=
  Ideal.Quotient.lift _ u (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hu, mul_zero])

theorem liftB_mk {n : ℕ} {R : Type} [CommRing R] (u : Fq[X][X] →+* R) (hu : u (FCn Fq n) = 0)
    (a : Fq[X][X]) : liftB Fq u hu (Ideal.Quotient.mk _ a) = u a :=
  Ideal.Quotient.lift_mk _ _ _

theorem liftB_comp {n : ℕ} {R : Type} [CommRing R] (u : Fq[X][X] →+* R) (hu : u (FCn Fq n) = 0) :
    (liftB Fq u hu).comp (algebraMap Fq[X][X] (BCn Fq n)) = u :=
  RingHom.ext fun a => by
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_eq]
    exact liftB_mk Fq u hu a

end Curve

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_EtArith_B3_Act =====
section

/-!
# S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart

`A` a normal domain (the chart of `A^2`), `K = Frac A`, `B` an `A`-algebra (the curve `C = Spec B ⊂ Spec A`),
`L = Frac B`, `O_A = proChart A K A`, `O_B = proChart B L B`, and `w : O_A → O_B` a ring map restricting to
`A → B` (`IsPullPt w`).
* `splits_minpoly`: `minpoly A b` splits in `O_A`; hence **`smul_mem_range`**: `σ • w b ∈ range w` for `σ ∈ π₁(B)`;
* `resAut w hw σ`: the induced automorphism of `O_A ⧸ ker w` over `A ⧸ (ker w).under A`;
* `exists_stab`: `Stab(Q) ↠ Aut((O_A ⧸ Q)/(A ⧸ Q ∩ A))` (profinite Mathlib theorem; local copy of CP4a's lemma);
* `exists_lift`, `lift_unique`: some unique `δ ∈ π₁(A)` has `w (δ • b) = σ • w b` (trivial inertia);
* **`iStar w hw : π₁(B) →* π₁(A)`** with `iStar_spec` and `iStar_smul_ker` (it lands in the decomposition group).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section Act

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]

/-- **Uniqueness of the lift** (inertia of `π₁(A)` is trivial). -/
theorem lift_unique (w : proChart A K A →+* proChart B L B) {σ : Pi1 B L} {δ δ' : Pi1 A K}
    (h : ∀ b, w (δ • b) = σ • w b) (h' : ∀ b, w (δ' • b) = σ • w b) : δ = δ' := by
  haveI : (RingHom.ker w).IsPrime := RingHom.ker_isPrime w
  have hmem : δ⁻¹ * δ' ∈ (RingHom.ker w).inertia (Pi1 A K) := fun b => by
    show (δ⁻¹ * δ') • b - b ∈ RingHom.ker w
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    apply MulAction.injective σ
    show σ • w ((δ⁻¹ * δ') • b) = σ • w b
    rw [← h, ← h', smul_smul, mul_inv_cancel_left]
  rw [inertia_proChart_eq_bot A K, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact hmem

end Act

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_SpaceFill_A_CnDVR =====
section

/-!
# S4-SpaceFill-A, file CnDVR: the generic point of `C_n` and the pull point `w_C`

* `isDVR_FCn`: `𝔽_q[x,y]_(FCn)` is a DVR (`n ≥ 1`), via Mathlib's `IsDiscreteValuationRing.TFAE`
  (principal maximal ideal);
* `exists_wC`, `wC`, `hwC`: a pro-chart pull point `w_C : O(A²)^∼ → O(C_n)^∼` (B3 `exists_pullPt`).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB3 Polynomial

section DVR

variable (Fq : Type) [Field Fq] [Fintype Fq]

theorem isDVR_FCn {n : ℕ} (hn : 0 < n) :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {FCn Fq n})) := by
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {FCn Fq n})) =
      Ideal.span {algebraMap Fq[X][X] (Localization.AtPrime (Ideal.span {FCn Fq n})) (FCn Fq n)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have hinj : Function.Injective
      (algebraMap Fq[X][X] (Localization.AtPrime (Ideal.span {FCn Fq n}))) :=
    IsLocalization.injective (Localization.AtPrime (Ideal.span {FCn Fq n}))
      (Ideal.span {FCn Fq n}).primeCompl_le_nonZeroDivisors
  have hnf : ¬ IsField (Localization.AtPrime (Ideal.span {FCn Fq n})) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot,
      map_eq_zero_iff _ hinj]
    exact FCn_ne_zero Fq hn
  have hpr : (IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {FCn Fq n}))).IsPrincipal :=
    ⟨⟨_, hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 0 4).2 hpr

  -- from Def_RP_EtArith_B3_EmbW.lean

end DVR

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_Frob =====
section

/-!
# S4-SpaceFill-A, file Frob: families of `p^m`-power Frobenius maps

`FrobFam Ω p` packages ring maps `fr m : Ω →+* Ω` with `fr m z = z ^ p ^ m`. With `q = p ^ e`, a point
"of level `r`" is a ring map `u` whose values are fixed by `fr (e * r)`, i.e. lie in `𝔽_(q^r)`.
* `FrobFam.ofCharP`: the standard family on a field of characteristic `p`;
* `pow_eq_of_fix`, `finite_range_of_fix`: a point of level `m ≥ 1` has finitely many values;
* `fix_of_card`: `fr e` fixes the image of `𝔽_q`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson Lefschetz

/-- A family of `p^m`-power Frobenius maps of the field `Ω`. -/
structure FrobFam (Ω : Type) [Field Ω] (p : ℕ) where
  /-- the `p^m`-power map -/
  fr : ℕ → Ω →+* Ω
  fr_apply : ∀ (m : ℕ) (z : Ω), fr m z = z ^ p ^ m

namespace FrobFam

/-- The standard family on a field of characteristic `p`. -/
def ofCharP (Ω : Type) [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] : FrobFam Ω p :=
  haveI : ExpChar Ω p := ExpChar.prime hp.out
  { fr := fun m => iterateFrobenius Ω p m
    fr_apply := fun m z => iterateFrobenius_def p m z }

variable {Ω : Type} [Field Ω] {p : ℕ} (Fr : FrobFam Ω p)

theorem pow_eq_of_fix {R : Type} {u : R → Ω} {m : ℕ} (hu : ∀ a, Fr.fr m (u a) = u a) (a : R) :
    u a ^ p ^ m = u a := by
  rw [← Fr.fr_apply]
  exact hu a

/-- A point of level `m ≥ 1` has finitely many values. -/
theorem finite_range_of_fix [hp : Fact p.Prime] {R : Type} {u : R → Ω} {m : ℕ} (hm : 0 < m)
    (hu : ∀ a, Fr.fr m (u a) = u a) : (Set.range u).Finite := by
  refine (finite_setOf_pow_eq (F := Ω) (Nat.one_lt_pow hm.ne' hp.out.one_lt)).subset ?_
  -- from Def_RP_Lefschetz_PtPro.lean
  rintro _ ⟨a, rfl⟩
  exact Fr.pow_eq_of_fix hu a

/-- `fr e` fixes the image of `𝔽_q` when `q = p ^ e`. -/
theorem fix_of_card {Fq : Type} [Field Fq] [Fintype Fq] {e : ℕ} (hq : Fintype.card Fq = p ^ e)
    (ι : Fq →+* Ω) (c : Fq) : Fr.fr e (ι c) = ι c := by
  rw [Fr.fr_apply, ← map_pow, ← hq, FiniteField.pow_card]

end FrobFam

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_Const =====
section

/-!
# S4-SpaceFill-A, file Const: Frobenius elements at points act as powers on constants

* **`isFrobPt_apply_const`**: if `F` is a Frobenius element (`IsFrobPt`) for `Fr.fr m` at some point and
  `char K = p`, then `F x = x ^ p ^ m` for every constant `x` (`x^((p^e)^n) = x`). The proof is the
  root-of-unity argument of B3 `iStar_mem_pi1geo`;
* `inv_mul_mem_pi1geo_of_isFrobPt`: two Frobenius elements of the same degree differ by `π₁^geo`;
* `isFrobLift_of_isFrobPt`: a degree-`e` Frobenius at a point is a Frobenius lift for `q = p ^ e`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh Lefschetz Polynomial

section Const

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- **A Frobenius element of degree `m` at a point acts as `x ↦ x ^ p ^ m` on constants.** -/
theorem isFrobPt_apply_const {p e m : ℕ} [hp : Fact p.Prime] [CharP K p] (he : 0 < e) {Ω : Type}
    [Field Ω] (Fr : FrobFam Ω p) {u : A →+* Ω} {F : Pi1 A K} (hF : IsFrobPt A K (Fr.fr m) u F)
    (x : maxUnram A K) (hx : IsConst (p ^ e) x) : F x = x ^ p ^ m := by
  -- `IsFrobPt` from Def_RP_Lefschetz_PtPro.lean; `Pi1`, `maxUnram` from Def_RP_GalCover.lean;
  -- `IsConst` from Def_RP_CurveCoh_Curve.lean
  obtain ⟨w, -, hwF⟩ := hF
  obtain ⟨n, hn, hxn⟩ := hx
  haveI : CharP (maxUnram A K) p :=
    charP_of_injective_algebraMap (algebraMap K (maxUnram A K)).injective p
  set N : ℕ := (p ^ e) ^ n with hN
  have hN1 : 1 < N := Nat.one_lt_pow hn.ne' (Nat.one_lt_pow he.ne' hp.out.one_lt)
  haveI : Nontrivial A := (algebraMap A K).domain_nontrivial
  have hxi : IsIntegral A x := by
    refine ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_X, hxn, sub_self]
  let b : proChart A K A := ⟨x, hxi⟩
  have hwb : w (F • b) = w b ^ p ^ m := by rw [hwF, Fr.fr_apply]
  by_contra hne
  set d : maxUnram A K := F x - x ^ p ^ m with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hNp : N = p ^ (e * n) := by rw [hN, ← pow_mul]
  have hxpow : (x ^ p ^ m) ^ N = x ^ p ^ m := by
    rw [← pow_mul, mul_comm, pow_mul, hxn]
  have hdN : d ^ N = d := by
    rw [hd, hNp, sub_pow_char_pow, ← hNp, ← map_pow, hxn, hxpow]
  have hd1 : d ^ (N - 1) = 1 := by
    have h2 : d ^ (N - 1) * d = 1 * d := by
      rw [← pow_succ, Nat.sub_add_cancel hN1.le, one_mul, hdN]
    exact mul_right_cancel₀ hd0 h2
  have hcoe : ((F • b - b ^ p ^ m : proChart A K A) : maxUnram A K) = d := by
    rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]
    rfl
  have hD1 : (F • b - b ^ p ^ m) ^ (N - 1) = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hcoe, OneMemClass.coe_one]
    exact hd1
  have hw1 := congrArg w hD1
  simp only [map_pow, map_sub, map_one] at hw1
  rw [hwb, sub_self, zero_pow (by omega)] at hw1
  exact zero_ne_one hw1

/-- Two Frobenius elements of the same degree (at possibly different points) differ by `π₁^geo`. -/
theorem inv_mul_mem_pi1geo_of_isFrobPt {p e m : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e) {Ω : Type}
    [Field Ω] (Fr : FrobFam Ω p) {u u' : A →+* Ω} {F F' : Pi1 A K} (hF : IsFrobPt A K (Fr.fr m) u F)
    (hF' : IsFrobPt A K (Fr.fr m) u' F') : F⁻¹ * F' ∈ pi1geo A K (p ^ e) := by
  refine (mem_pi1geo A K (p ^ e) _).2 fun x hx => ?_
  -- from Def_RP_CurveCoh_Curve.lean
  show F.symm (F' x) = x
  rw [isFrobPt_apply_const he Fr hF' x hx, ← isFrobPt_apply_const he Fr hF x hx,
    AlgEquiv.symm_apply_apply]

/-- A degree-`e` Frobenius element at a point is a Frobenius lift for `q = p ^ e`. -/
theorem isFrobLift_of_isFrobPt {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e) {Ω : Type} [Field Ω]
    (Fr : FrobFam Ω p) {u : A →+* Ω} {F : Pi1 A K} (hF : IsFrobPt A K (Fr.fr e) u F) :
    IsFrobLift A K (p ^ e) F :=
  -- `IsFrobLift` from Def_RP_CurveCoh_Curve.lean
  fun x hx => isFrobPt_apply_const he Fr hF x hx

end Const

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_CnDeriv =====
section

/-!
# S4-SpaceFill-A, file CnDeriv: the curve equation is separable in `y`, and `𝔽_q[x] → B_n` is injective

* `derivative_Fpoly`: `∂/∂y (y^Q - y - (x^(Q+1) - x^2)) = -1` when `Q = 0` in the field;
* `cast_QCn`, `derivative_FCn`, `monic_FCn`;
* `algebraMap_BCn_injective` (`0 < n`): `FCn` has `y`-degree `q^n ≥ 2`, so it divides no nonzero constant;
* `aeval_mk_X`, `adjoin_mk_X`, `aeval_mk_X_FCn`: `B_n = 𝔽_q[x][ȳ]` with `FCn(ȳ) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

theorem derivative_Fpoly (K0 : Type) [Field K0] (Q : ℕ) (hQ : (Q : K0) = 0) :
    derivative (Fpoly K0 Q) = -1 := by
  rw [Fpoly, derivative_sub, derivative_X_pow, derivative_add, derivative_X, derivative_C, add_zero,
    ← map_natCast (C : K0 →+* K0[X]) Q, hQ, map_zero, map_zero, zero_mul, zero_sub]

section Curve

variable (Fq : Type) [Field Fq] [Fintype Fq]

theorem cast_QCn {n : ℕ} (hn : 0 < n) : ((QCn Fq n : ℕ) : Fq) = 0 := by
  rw [QCn, Nat.cast_pow, FiniteField.cast_card_eq_zero, zero_pow hn.ne']

theorem derivative_FCn {n : ℕ} (hn : 0 < n) : derivative (FCn Fq n) = -1 :=
  derivative_Fpoly Fq _ (cast_QCn Fq hn)

theorem monic_FCn {n : ℕ} (hn : 0 < n) : (FCn Fq n).Monic :=
  monic_Fpoly Fq _ (two_le_QCn Fq hn)

theorem algebraMap_BCn_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (algebraMap Fq[X] (BCn Fq n) : Fq[X] →+* BCn Fq n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [IsScalarTower.algebraMap_apply Fq[X] Fq[X][X] (BCn Fq n), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.algebraMap_eq] at ha
  by_contra h0
  have h1 := natDegree_le_of_dvd ha (C_ne_zero.2 h0)
  rw [natDegree_C, FCn, natDegree_Fpoly Fq _ (two_le_QCn Fq hn)] at h1
  have h2 := two_le_QCn Fq hn
  omega

theorem aeval_mk_X (n : ℕ) (g : Fq[X][X]) :
    aeval (Ideal.Quotient.mk (Ideal.span {FCn Fq n}) X) g = Ideal.Quotient.mk (Ideal.span {FCn Fq n}) g := by
  rw [← Ideal.Quotient.mkₐ_eq_mk Fq[X], aeval_algHom_apply, aeval_X_left_apply]

theorem adjoin_mk_X (n : ℕ) :
    Algebra.adjoin Fq[X] {Ideal.Quotient.mk (Ideal.span {FCn Fq n}) X} = ⊤ := by
  rw [eq_top_iff]
  rintro b -
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h := Polynomial.aeval_mem_adjoin_singleton (R := Fq[X])
    (x := Ideal.Quotient.mk (Ideal.span {FCn Fq n}) X) (p := g)
  rwa [aeval_mk_X] at h

theorem aeval_mk_X_FCn (n : ℕ) :
    aeval (Ideal.Quotient.mk (Ideal.span {FCn Fq n}) X) (FCn Fq n) = 0 := by
  rw [aeval_mk_X, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

end Curve

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_NormGen =====
section

/-!
# S4-SpaceFill-A, file NormGen: a monogenic extension with derivative `-1` is integrally closed

Generic lemma first (rule 8). `R` integrally closed with fraction field `K`; `B = R[ζ]` a domain with fraction
field `L`; `f` monic, irreducible over `K`, `f' = -1`, `f(ζ) = 0`. Then `B` is integrally closed.
Proof: the discriminant `d` of the power basis of `ζ` over `K` is `±N(f'(ζ)) = ±1`, so `d * d = 1`
and `d ∈ R` is a unit. `Algebra.discr_mul_isIntegral_mem_adjoin` then puts every element of `L` integral over
`R` into `R[ζ] = B`. The argument is the one of Def_RP_EtPi1Geo_Disc.lean `mem_adjoin_of_pow_eq_self`
(copied structure, with the unit argument replaced).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial IntermediateField

theorem neg_one_pow_mul_self {K : Type} [Field K] (a b : ℕ) :
    ((-1 : K) ^ a * (-1) ^ b) * ((-1) ^ a * (-1) ^ b) = 1 := by
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, ← two_mul, ← two_mul, pow_mul, pow_mul, neg_one_sq,
    one_pow, one_pow, one_mul]

section Gen

variable {R K B L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [IsDomain B] [Algebra R B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra R L] [IsScalarTower R B L] [Algebra K L] [IsScalarTower R K L]

/-- `L = K⟮ζ⟯` when `B = R[ζ]`. -/
theorem mem_adjoin_of_gen {ζ : B} (hgen : Algebra.adjoin R {ζ} = ⊤) (z : L) :
    z ∈ K⟮algebraMap B L ζ⟯ := by
  have hB : ∀ b : B, algebraMap B L b ∈ K⟮algebraMap B L ζ⟯ := by
    intro b
    have hb : b ∈ Algebra.adjoin R {ζ} := by
      rw [hgen]
      exact Algebra.mem_top
    have hm : algebraMap B L b ∈ (Algebra.adjoin R {ζ}).map (IsScalarTower.toAlgHom R B L) :=
      Subalgebra.mem_map.2 ⟨b, hb, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_singleton, IsScalarTower.toAlgHom_apply] at hm
    have hle : Algebra.adjoin R {algebraMap B L ζ} ≤
        (K⟮algebraMap B L ζ⟯.toSubalgebra.restrictScalars R) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem_adjoin_simple_self K _))
    exact hle hm
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  exact div_mem (hB a) (hB b)

variable (K L) in
include K L in
/-- **Monogenic with `f' = -1` ⇒ integrally closed.** -/
theorem isIntegrallyClosed_of_derivative {f : R[X]} (hm : f.Monic)
    (hirr : Irreducible (f.map (algebraMap R K))) (hd : derivative f = -1) {ζ : B} (hζ : aeval ζ f = 0)
    (hgen : Algebra.adjoin R {ζ} = ⊤) : IsIntegrallyClosed B := by
  have hαf : aeval (algebraMap B L ζ) f = 0 := by rw [aeval_algebraMap_apply, hζ, map_zero]
  have hαR : IsIntegral R (algebraMap B L ζ) := ⟨f, hm, by rw [← aeval_def]; exact hαf⟩
  have hαi : IsIntegral K (algebraMap B L ζ) := hαR.tower_top
  have hfα : aeval (algebraMap B L ζ) (f.map (algebraMap R K)) = 0 := by
    rw [aeval_map_algebraMap, hαf]
  have hmin : minpoly K (algebraMap B L ζ) = f.map (algebraMap R K) :=
    (minpoly.eq_of_irreducible_of_monic hirr hfα (hm.map _)).symm
  have hdK : derivative (f.map (algebraMap R K)) = -1 := by
    rw [derivative_map, hd, Polynomial.map_neg, Polynomial.map_one]
  have hsep : IsSeparable K (algebraMap B L ζ) := by
    show (minpoly K (algebraMap B L ζ)).Separable
    rw [hmin, separable_def, hdK]
    exact isCoprime_one_right.neg_right
  have : Algebra.IsSeparable K K⟮algebraMap B L ζ⟯ := (isSeparable_adjoin_simple_iff_isSeparable K L).2 hsep
  have : FiniteDimensional K K⟮algebraMap B L ζ⟯ := adjoin.finiteDimensional hαi
  set pb := adjoin.powerBasis hαi with hpb
  have hgenpb : pb.gen = AdjoinSimple.gen K (algebraMap B L ζ) := adjoin.powerBasis_gen hαi
  let g : K⟮algebraMap B L ζ⟯ →ₐ[R] L := (K⟮algebraMap B L ζ⟯).val.restrictScalars R
  have hg : Function.Injective g := (K⟮algebraMap B L ζ⟯).val.toRingHom.injective
  have hgi : IsIntegral R pb.gen := by
    rw [← isIntegral_algHom_iff g hg, hgenpb]
    exact hαR
  -- the discriminant squares to `1`
  have hminpb : minpoly K pb.gen = f.map (algebraMap R K) := by
    rw [hgenpb, minpoly_gen, hmin]
  have hdd : Algebra.discr K pb.basis * Algebra.discr K pb.basis = 1 := by
    rw [Algebra.discr_powerBasis_eq_norm, hminpb, hdK, map_neg, map_one,
      ← map_one (algebraMap K K⟮algebraMap B L ζ⟯), ← map_neg (algebraMap K K⟮algebraMap B L ζ⟯),
      Algebra.norm_algebraMap]
    exact neg_one_pow_mul_self _ _
  have hdi : IsIntegral R (Algebra.discr K pb.basis) := Algebra.discr_isIntegral K fun i => by
    rw [PowerBasis.coe_basis]
    exact hgi.pow _
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hdi
  have hinv : algebraMap R K r * Algebra.discr K pb.basis = 1 := by rw [hr, hdd]
  -- every `x ∈ L` integral over `B` lies in `B`
  have hBint : Algebra.IsIntegral R B := ⟨fun b => by
    have hb : b ∈ Algebra.adjoin R {ζ} := by
      rw [hgen]
      exact Algebra.mem_top
    have hζi : ζ ∈ integralClosure R B := ⟨f, hm, by rw [← aeval_def]; exact hζ⟩
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 hζi)) hb⟩
  refine (isIntegrallyClosed_iff L).2 fun {x} hx => ?_
  have hxR : IsIntegral R x := isIntegral_trans (A := B) x hx
  -- from the library usage pattern Def_RP_EtPBC_A_NagC.lean `isIntegral_trans (A := D) x hx`
  have hxK : x ∈ K⟮algebraMap B L ζ⟯ := mem_adjoin_of_gen hgen x
  have hzi : IsIntegral R (⟨x, hxK⟩ : K⟮algebraMap B L ζ⟯) := by
    rw [← isIntegral_algHom_iff g hg]
    exact hxR
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgi hzi
  have hx' : (⟨x, hxK⟩ : K⟮algebraMap B L ζ⟯) ∈ Algebra.adjoin R {pb.gen} := by
    have h := Subalgebra.smul_mem _ hmem r
    rwa [← algebraMap_smul K, smul_smul, hinv, one_smul] at h
  have hmap : x ∈ (Algebra.adjoin R {pb.gen}).map g := Subalgebra.mem_map.2 ⟨_, hx', rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton, hgenpb] at hmap
  have hmap' : x ∈ Algebra.adjoin R {algebraMap B L ζ} := hmap
  have hB' : Algebra.adjoin R {algebraMap B L ζ} = (Algebra.adjoin R {ζ}).map (IsScalarTower.toAlgHom R B L) := by
    rw [AlgHom.map_adjoin, Set.image_singleton, IsScalarTower.toAlgHom_apply]
  rw [hB', hgen] at hmap'
  obtain ⟨y, -, hy⟩ := Subalgebra.mem_map.1 hmap'
  exact ⟨y, hy⟩

end Gen

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_CnNormal =====
section

/-!
# S4-SpaceFill-A, file CnNormal: **`C_n` is normal** (`cnNormal : CnNormalStmt Fq`)

Instance of NormGen with `R = 𝔽_q[x]`, `K = Frac 𝔽_q[x]`, `B = B_n`, `L = Frac B_n`, `ζ = ȳ`, `f = FCn`:
monic (`monic_FCn`), irreducible over `K` by Gauss (`irreducible_FCn` and
`Monic.irreducible_iff_irreducible_map_fraction_map`), `f' = -1` (`derivative_FCn`), `B_n = 𝔽_q[x][ȳ]`.
This replaces part 2's planned route through `isRegularRing_of_etale`; no library lemma beyond Mathlib is used.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open Polynomial

/-- **`C_n` is normal** (`n ≥ 1`). -/
theorem isIntegrallyClosed_BCn (Fq : Type) [Field Fq] [Fintype Fq] {n : ℕ} (hn : 0 < n) :
    IsIntegrallyClosed (BCn Fq n) := by
  haveI : FaithfulSMul Fq[X] (LCn Fq n) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq Fq[X] (BCn Fq n) (LCn Fq n)]
    exact (IsFractionRing.injective (BCn Fq n) (LCn Fq n)).comp (algebraMap_BCn_injective Fq hn))
  letI : Algebra (FractionRing Fq[X]) (LCn Fq n) := FractionRing.liftAlgebra Fq[X] (LCn Fq n)
  haveI : IsScalarTower Fq[X] (FractionRing Fq[X]) (LCn Fq n) :=
    FractionRing.isScalarTower_liftAlgebra Fq[X] (LCn Fq n)
  -- pattern from Def_RP_EtPBC_A_NagB.lean (`FractionRing.liftAlgebra`, `faithfulSMul_iff_algebraMap_injective`)
  have hm := monic_FCn Fq hn
  have hirr : Irreducible ((FCn Fq n).map (algebraMap Fq[X] (FractionRing Fq[X]))) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := FractionRing Fq[X])).1 (irreducible_FCn Fq hn)
  exact isIntegrallyClosed_of_derivative (K := FractionRing Fq[X]) (L := LCn Fq n) hm hirr
    (derivative_FCn Fq hn) (aeval_mk_X_FCn Fq n) (adjoin_mk_X Fq n)

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_Points =====
section

/-!
# S4-SpaceFill-A, file Points: points of level `r` on `C_r` and their Frobenius elements

* `charP_BCn`, `charP_LCn`;
* `map_FCn_of_fix`: a point of `A²` of level `r` lies on `C_r` (`A²(𝔽_(q^r)) ⊂ C_r`);
* `exists_frob_on_Cn`: its lift to `C_r` has a degree-`fr (e * r)` Frobenius element (Lefschetz
  `exists_isFrobPt`, normality from `isIntegrallyClosed_BCn`);
* `pt00`, `exists_frob_deg1`, **`isFrobLift_deg1`**: the image under `i_*` of a Frobenius element at the
  `𝔽_q`-point `(0,0)` of `C_r` is a Frobenius lift of `A²`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB3 Lefschetz Polynomial

theorem charP_BCn (Fq : Type) [Field Fq] [Fintype Fq] (p : ℕ) [CharP Fq p] (n : ℕ) : CharP (BCn Fq n) p :=
  charP_of_injective_algebraMap (algebraMap Fq (BCn Fq n)).injective p

theorem charP_LCn (Fq : Type) [Field Fq] [Fintype Fq] (p : ℕ) [CharP Fq p] (n : ℕ) : CharP (LCn Fq n) p :=
  haveI := charP_BCn Fq p n
  charP_of_injective_algebraMap (IsFractionRing.injective (BCn Fq n) (LCn Fq n)) p

section Points

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (Fr : FrobFam Ω p)

/-- **`A²(𝔽_(q^r)) ⊂ C_r`.** -/
theorem map_FCn_of_fix (hq : Fintype.card Fq = p ^ e) {r : ℕ} {u : Fq[X][X] →+* Ω}
    (hu : ∀ a, Fr.fr (e * r) (u a) = u a) : u (FCn Fq r) = 0 := by
  have hQ : QCn Fq r = p ^ (e * r) := by rw [QCn, hq, ← pow_mul]
  refine map_FCn_eq_zero Fq u ?_ ?_
  · rw [hQ]
    exact Fr.pow_eq_of_fix hu _
  · rw [hQ]
    exact Fr.pow_eq_of_fix hu _

/-- The lift to `C_r` of a point of level `r` has a Frobenius element. -/
theorem exists_frob_on_Cn (hq : Fintype.card Fq = p ^ e) (he : 0 < e) {r : ℕ}
    (hr : 0 < r) (u : Fq[X][X] →+* Ω) (hu : ∀ a, Fr.fr (e * r) (u a) = u a) :
    ∃ F : Pi1 (BCn Fq r) (LCn Fq r),
      IsFrobPt (BCn Fq r) (LCn Fq r) (Fr.fr (e * r)) (liftB Fq u (map_FCn_of_fix Fr hq hu)) F := by
  haveI := isIntegrallyClosed_BCn Fq hr
  apply exists_isFrobPt
  -- from Def_RP_Lefschetz_PtPro.lean
  · intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [liftB_mk]
    exact hu a
  · refine (Fr.finite_range_of_fix (Nat.mul_pos he hr) hu).subset ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, (liftB_mk Fq u _ a).symm⟩

/-- The `𝔽_q`-point `(0,0)` of `A²`. -/
def pt00 (ι : Fq →+* Ω) : Fq[X][X] →+* Ω := eval₂RingHom (eval₂RingHom ι 0) 0

theorem pt00_apply (ι : Fq →+* Ω) (a : Fq[X][X]) : pt00 ι a = ι ((a.coeff 0).coeff 0) := by
  rw [pt00, coe_eval₂RingHom, eval₂_at_zero, coe_eval₂RingHom, eval₂_at_zero]

/-- `(0,0)` lies on every `C_n`. -/
theorem pt00_FCn (ι : Fq →+* Ω) (n : ℕ) : pt00 ι (FCn Fq n) = 0 := by
  have hQ : QCn Fq n ≠ 0 := (QCn_pos Fq n).ne'
  refine map_FCn_eq_zero Fq (pt00 ι) ?_ ?_
  · rw [pt00_apply, coeff_C_zero, coeff_X_zero, map_zero, zero_pow hQ]
  · rw [pt00_apply, coeff_X_zero, coeff_zero, map_zero, zero_pow hQ]

theorem pt00_fix (hq : Fintype.card Fq = p ^ e) (ι : Fq →+* Ω) (a : Fq[X][X]) :
    Fr.fr e (pt00 ι a) = pt00 ι a := by
  rw [pt00_apply]
  exact Fr.fix_of_card hq ι _

/-- A degree-one Frobenius element of `C_r` at `(0,0)`. -/
theorem exists_frob_deg1 (ι : Fq →+* Ω) (hq : Fintype.card Fq = p ^ e)
    (he : 0 < e) {r : ℕ} (hr : 0 < r) :
    ∃ F₀ : Pi1 (BCn Fq r) (LCn Fq r),
      IsFrobPt (BCn Fq r) (LCn Fq r) (Fr.fr e) (liftB Fq (pt00 ι) (pt00_FCn ι r)) F₀ := by
  haveI := isIntegrallyClosed_BCn Fq hr
  apply exists_isFrobPt
  · intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [liftB_mk]
    exact pt00_fix Fr hq ι a
  · refine (Fr.finite_range_of_fix he (pt00_fix Fr hq ι)).subset ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, (liftB_mk Fq (pt00 ι) _ a).symm⟩

end Points

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_RankinFamily_Chart =====
section

/-!
# S4-RankinFamily, file Chart: the space-filling curve `C_r` as a function-field chart (K10)

`L_r = Frac B_r`, `B_r = 𝔽_q[x][Y]/(F_r)` (S4-SpaceFill-A). For `r > 0` (`[Fact (0 < r)]`):
* `L_r` is a separable function field over `𝔽_q(x)` (`algRatFunc_LCn`, `functionField_LCn`, `isSeparable_LCn`),
  generated by the class `yC` of `Y`;
* `B_r ≅ Rfin 𝔽_q L_r` (**`eRfin`**, `B_r` is finite over `𝔽_q[x]` and integrally closed);
* `maxUnram B_r L_r = maxUnram (Rfin 𝔽_q L_r) L_r` (**`maxUnram_BCn_eq`**), so `Pi1 B_r L_r ≃ₜ* Pi1 (Rfin) L_r`
  (`cgC := pi1Congr maxUnram_BCn_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh Lefschetz SpaceFillA

variable (Fq : Type) [Field Fq] [Fintype Fq] (r : ℕ) [hr : Fact (0 < r)]

theorem algebraMap_LCn_injective : Function.Injective (algebraMap Fq[X] (LCn Fq r)) := by
  rw [IsScalarTower.algebraMap_eq Fq[X] (BCn Fq r) (LCn Fq r)]
  exact (IsFractionRing.injective (BCn Fq r) (LCn Fq r)).comp (algebraMap_BCn_injective Fq hr.out)

/-- `𝔽_q(x) → L_r`. -/
instance algRatFunc_LCn : Algebra (RatFunc Fq) (LCn Fq r) :=
  (IsFractionRing.lift (algebraMap_LCn_injective Fq r)).toAlgebra

instance isScalarTower_LCn : IsScalarTower Fq[X] (RatFunc Fq) (LCn Fq r) :=
  IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap (algebraMap_LCn_injective Fq r) x).symm

/-- `B_r → L_r` (named, built from `IsScalarTower.toAlgHom`: unifying `algebraMap (BCn Fq r) (LCn Fq r)` with an
expected `→+*` type fails, its `CommSemiring` instance is still a metavariable then). -/
def toL : BCn Fq r →+* LCn Fq r := (IsScalarTower.toAlgHom Fq[X] (BCn Fq r) (LCn Fq r)).toRingHom

theorem toL_apply (b : BCn Fq r) : toL Fq r b = IsScalarTower.toAlgHom Fq[X] (BCn Fq r) (LCn Fq r) b := rfl

theorem toL_injective : Function.Injective (toL Fq r) := IsFractionRing.injective (BCn Fq r) (LCn Fq r)

/-- The class of `Y` in `L_r`. -/
def yC : LCn Fq r := toL Fq r (Ideal.Quotient.mk (Ideal.span {FCn Fq r}) X)

theorem isIntegral_mkX : IsIntegral Fq[X] (Ideal.Quotient.mk (Ideal.span {FCn Fq r}) X : BCn Fq r) :=
  ⟨FCn Fq r, monic_FCn Fq hr.out, by rw [← aeval_def]; exact aeval_mk_X_FCn Fq r⟩

instance isIntegral_BCn : Algebra.IsIntegral Fq[X] (BCn Fq r) :=
  ⟨fun b => Polynomial.Monic.quotient_isIntegral (monic_FCn Fq hr.out) (Ideal.subset_span (Set.mem_singleton _)) b⟩

theorem aeval_yC (p : Fq[X][X]) :
    aeval (yC Fq r) p = toL Fq r (Ideal.Quotient.mk (Ideal.span {FCn Fq r}) p) := by
  rw [yC, toL_apply, toL_apply, Polynomial.aeval_algHom_apply, aeval_mk_X]

theorem isIntegral_yC : IsIntegral (RatFunc Fq) (yC Fq r) := by
  have h1 : IsIntegral Fq[X] (yC Fq r) := by
    rw [yC, toL_apply]
    exact (isIntegral_mkX Fq r).map (IsScalarTower.toAlgHom Fq[X] (BCn Fq r) (LCn Fq r))
  exact h1.tower_top

theorem adjoin_yC : IntermediateField.adjoin (RatFunc Fq) {yC Fq r} = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hB : ∀ c : BCn Fq r, toL Fq r c ∈
      IntermediateField.adjoin (RatFunc Fq) {yC Fq r} := by
    intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← aeval_yC, ← Polynomial.aeval_map_algebraMap (RatFunc Fq)]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := BCn Fq r) z
  have ha := hB a
  have hb := hB b
  rw [toL_apply, IsScalarTower.toAlgHom_apply] at ha hb
  exact div_mem ha hb

/-- `𝔽_q(x)⟮y⟯ ≃ L_r`. -/
def eT : (IntermediateField.adjoin (RatFunc Fq) {yC Fq r}) ≃ₐ[RatFunc Fq] LCn Fq r :=
  (IntermediateField.equivOfEq (adjoin_yC Fq r)).trans IntermediateField.topEquiv

instance functionField_LCn : FunctionField Fq (LCn Fq r) := by
  have := IntermediateField.adjoin.finiteDimensional (isIntegral_yC Fq r)
  exact (eT Fq r).toLinearEquiv.finiteDimensional

theorem separable_FCn : (FCn Fq r).Separable := by
  rw [separable_def, derivative_FCn Fq hr.out]
  exact isCoprime_one_right.neg_right

theorem isSeparable_yC : IsSeparable (RatFunc Fq) (yC Fq r) := by
  have hs : ((FCn Fq r).map (algebraMap Fq[X] (RatFunc Fq))).Separable := (separable_FCn Fq r).map
  have h0 : aeval (yC Fq r) ((FCn Fq r).map (algebraMap Fq[X] (RatFunc Fq))) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, aeval_yC, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  exact hs.of_dvd (minpoly.dvd _ _ h0)

instance isSeparable_LCn : Algebra.IsSeparable (RatFunc Fq) (LCn Fq r) := by
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc Fq) (LCn Fq r)).2
    (isSeparable_yC Fq r)
  exact Algebra.IsSeparable.of_algHom (F := RatFunc Fq) (E := LCn Fq r)
    (E' := ↥(IntermediateField.adjoin (RatFunc Fq) {yC Fq r})) (eT Fq r).symm.toAlgHom

/-- `B_r → Rfin 𝔽_q L_r`. -/
def toRfin : BCn Fq r →ₐ[Fq[X]] Rfin Fq (LCn Fq r) :=
  (IsScalarTower.toAlgHom Fq[X] (BCn Fq r) (LCn Fq r)).codRestrict (integralClosure Fq[X] (LCn Fq r))
    fun b => (Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom Fq[X] (BCn Fq r) (LCn Fq r))

theorem toRfin_val (b : BCn Fq r) : ((toRfin Fq r b : Rfin Fq (LCn Fq r)) : LCn Fq r) = toL Fq r b := rfl

theorem toRfin_bijective : Function.Bijective (toRfin Fq r) := by
  have := isIntegrallyClosed_BCn Fq hr.out
  refine ⟨fun a b hab => toL_injective Fq r (by rw [← toRfin_val, ← toRfin_val, hab]), fun x => ?_⟩
  have hx : IsIntegral (BCn Fq r) (x : LCn Fq r) := (show IsIntegral Fq[X] (x : LCn Fq r) from x.2).tower_top
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  refine ⟨b, Subtype.ext ?_⟩
  rw [toRfin_val, toL_apply, IsScalarTower.toAlgHom_apply]
  exact hb

/-- **`B_r ≅ Rfin 𝔽_q L_r`**. -/
def eRfin : BCn Fq r ≃ₐ[Fq[X]] Rfin Fq (LCn Fq r) := AlgEquiv.ofBijective (toRfin Fq r) (toRfin_bijective Fq r)

theorem eRfin_val (b : BCn Fq r) : ((eRfin Fq r b : Rfin Fq (LCn Fq r)) : LCn Fq r) = toL Fq r b := rfl

/-- **The two charts of `C_r` have the same maximal unramified extension.** -/
theorem maxUnram_BCn_eq : maxUnram (BCn Fq r) (LCn Fq r) = maxUnram (Rfin Fq (LCn Fq r)) (LCn Fq r) := by
  rw [maxUnram_eq_tower Fq[X] (BCn Fq r) (LCn Fq r)]
  exact (maxUnram_rfin Fq (LCn Fq r)).symm

/-- `Pi1 B_r L_r ≃ₜ* Pi1 (Rfin 𝔽_q L_r) L_r`. -/
def cgC : Pi1 (BCn Fq r) (LCn Fq r) ≃ₜ* Pi1 (Rfin Fq (LCn Fq r)) (LCn Fq r) := pi1Congr (maxUnram_BCn_eq Fq r)

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_ChartF =====
section

/-!
# S4-RankinFamily, file ChartF: Frobenius points and the tower on the two charts of `C_r` (K10)

* `pi1Congr_symm_apply'`: `(pi1Congr h).symm σ = pi1Congr h.symm σ`;
* `isFrobPt_toBCn` / `isFrobPt_toRfin`: Frobenius points move between the charts `B_r` and `Rfin 𝔽_q L_r` along
  `eRfin` and `cgC`;
* `resC F`: `F` restricted to `C_r` on the chart `Rfin 𝔽_q L_r` (`F0inf_resC`);
* `map_glΩ_resC`, `map_glΩ_eq_of_map_towerGL_eq`: the geometric monodromy images agree.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh Lefschetz SpaceFillA EtArithB3 EtArithC2

section Congr

variable {A B K : Type} [CommRing A] [CommRing B] [Field K] [Algebra A K] [Algebra B K]

theorem pi1Congr_pi1Congr_symm (h : maxUnram A K = maxUnram B K) (σ : Pi1 B K) :
    pi1Congr h (pi1Congr h.symm σ) = σ := by
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  obtain ⟨x', hx'⟩ : ∃ x' : maxUnram A K, (x' : AlgebraicClosure K) = x := ⟨⟨x, by rw [h]; exact x.2⟩, rfl⟩
  rw [pi1Congr_val h _ x' x hx', pi1Congr_val h.symm σ x x' hx'.symm]

theorem pi1Congr_symm_apply' (h : maxUnram A K = maxUnram B K) (σ : Pi1 B K) :
    (pi1Congr h).symm σ = pi1Congr h.symm σ := by
  apply (pi1Congr h).injective
  rw [ContinuousMulEquiv.apply_symm_apply, pi1Congr_pi1Congr_symm]

theorem isFrobPt_congr_equiv {R S : Type} [CommRing R] [CommRing S] [Algebra R K] [Algebra S K] (e : S ≃+* R)
    (he : ∀ s, algebraMap R K (e s) = algebraMap S K s) (h : maxUnram R K = maxUnram S K) {Ω : Type} [Field Ω]
    (Fr : Ω →+* Ω) (u : S →+* Ω) (F : Pi1 S K) (hF : IsFrobPt S K Fr u F) (u' : R →+* Ω)
    (hu' : ∀ s, u' (e s) = u s) : IsFrobPt R K Fr u' (pi1Congr h.symm F) := by
  letI : Algebra R S := e.symm.toRingHom.toAlgebra
  haveI : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun x => by
    obtain ⟨s, rfl⟩ := e.surjective x
    show algebraMap R K (e s) = algebraMap S K (e.symm (e s))
    rw [RingEquiv.symm_apply_apply, he]
  haveI : Algebra.IsIntegral R S := ⟨fun s => by
    have h1 : algebraMap R S (e s) = s := e.symm_apply_apply s
    rw [← h1]
    exact isIntegral_algebraMap⟩
  have h2 := isFrobPt_congr R S K h Fr u F hF
  rw [pi1Congr_symm_apply'] at h2
  have h3 : u.comp (algebraMap R S) = u' := RingHom.ext fun x => by
    obtain ⟨s, rfl⟩ := e.surjective x
    rw [RingHom.comp_apply, hu']
    exact congrArg u (e.symm_apply_apply s)
  rw [← h3]
  exact h2

end Congr

section Tower

end Tower

variable (Fq : Type) [Field Fq] [Fintype Fq] (r : ℕ) [hr : Fact (0 < r)]

/-- `B_r → Rfin 𝔽_q L_r` as an algebra (local use only). -/
abbrev algBR : Algebra (BCn Fq r) (Rfin Fq (LCn Fq r)) := (toRfin Fq r).toRingHom.toAlgebra

theorem cgC_apply' (σ : Pi1 (BCn Fq r) (LCn Fq r)) : cgC Fq r σ = pi1Congr (maxUnram_BCn_eq Fq r) σ := rfl

/-- A Frobenius point of the chart `Rfin` is one of the chart `B_r`. -/
theorem isFrobPt_toBCn {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (v : Rfin Fq (LCn Fq r) →+* Ω)
    (σ : Pi1 (Rfin Fq (LCn Fq r)) (LCn Fq r)) (hσ : IsFrobPt (Rfin Fq (LCn Fq r)) (LCn Fq r) Fr v σ) :
    IsFrobPt (BCn Fq r) (LCn Fq r) Fr (v.comp (toRfin Fq r).toRingHom) ((cgC Fq r).symm σ) := by
  letI := algBR Fq r
  haveI : IsScalarTower (BCn Fq r) (Rfin Fq (LCn Fq r)) (LCn Fq r) := IsScalarTower.of_algebraMap_eq fun b =>
    ((toRfin_val Fq r b).trans ((toL_apply Fq r b).trans (IsScalarTower.toAlgHom_apply _ _ _ b))).symm
  haveI : Algebra.IsIntegral (BCn Fq r) (Rfin Fq (LCn Fq r)) := ⟨fun x => by
    obtain ⟨b, rfl⟩ := (toRfin_bijective Fq r).2 x
    exact isIntegral_algebraMap⟩
  exact isFrobPt_congr (BCn Fq r) (Rfin Fq (LCn Fq r)) (LCn Fq r) (maxUnram_BCn_eq Fq r) Fr v σ hσ

/-- A Frobenius point of the chart `B_r` is one of the chart `Rfin`. -/
theorem isFrobPt_toRfin {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : BCn Fq r →+* Ω)
    (F : Pi1 (BCn Fq r) (LCn Fq r)) (hF : IsFrobPt (BCn Fq r) (LCn Fq r) Fr u F) :
    IsFrobPt (Rfin Fq (LCn Fq r)) (LCn Fq r) Fr (u.comp (eRfin Fq r).toRingEquiv.symm.toRingHom) (cgC Fq r F) :=
  isFrobPt_congr_equiv (R := Rfin Fq (LCn Fq r)) (S := BCn Fq r) (eRfin Fq r).toRingEquiv
    (fun b => (eRfin_val Fq r b).trans ((toL_apply Fq r b).trans (IsScalarTower.toAlgHom_apply _ _ _ b)))
    (maxUnram_BCn_eq Fq r).symm Fr u F hF _ fun s => congrArg u ((eRfin Fq r).symm_apply_apply s)

section Res

variable {O : Type} [CommRing O] {d : ℕ}

theorem cgCm_apply (τ : Pi1 (Rfin Fq (LCn Fq r)) (LCn Fq r)) :
    (cgC Fq r).symm.toMulEquiv.toMonoidHom τ = (cgC Fq r).symm τ := rfl

theorem continuous_cgCm : Continuous (cgC Fq r).symm.toMulEquiv.toMonoidHom := (cgC Fq r).symm.continuous

end Res

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_OmegaChg =====
section

/-!
# S4-RankinFamily, file OmegaChg: changing the field of a Frobenius point (K10)

* `fr_fix_mul`, `isFrobPt_pow'`: a point fixed by `Fr_n` is fixed by `Fr_{nk}`, and `σ^k` is a Frobenius for
  `Fr_{nk}` (Lefschetz `IsFrobPt`, any field `Ω` with a `FrobFam`);
* **`exists_pt_change`**: a Frobenius point `u : A → Ω` fixed by `Fr_n` (`n ≥ 1`) moves into any algebraically
  closed `𝔽_q`-algebra `Ω'` with the same Frobenius element `σ`, compatibly with `𝔽_q`;
* `wd_isFrobPt_iff`, `wd_fix`: WeightDrop's points (`K̄`, `q^m`-power map) are Lefschetz points for
  `FrobFam.ofCharP K̄ p` at `e m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh Lefschetz SpaceFillA

section Pow

variable {Ω : Type} [Field Ω] {p : ℕ} (Fr : FrobFam Ω p)

theorem fr_fix_mul {z : Ω} {n : ℕ} (hz : Fr.fr n z = z) (k : ℕ) : Fr.fr (n * k) z = z := by
  induction k with
  | zero => rw [mul_zero, Fr.fr_apply, pow_zero, pow_one]
  | succ k ih =>
    rw [Fr.fr_apply] at hz ih ⊢
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hz]

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem isFrobPt_pow' {n : ℕ} {u : A →+* Ω} {σ : Pi1 A K} (h : Lefschetz.IsFrobPt A K (Fr.fr n) u σ) (k : ℕ) :
    Lefschetz.IsFrobPt A K (Fr.fr (n * k)) u (σ ^ k) := by
  obtain ⟨w, hw, hσ⟩ := h
  refine ⟨w, hw, fun b => ?_⟩
  induction k generalizing b with
  | zero => rw [pow_zero, one_smul, Fr.fr_apply, mul_zero, pow_zero, pow_one]
  | succ k ih =>
    rw [pow_succ, mul_smul, ih, hσ, Fr.fr_apply, Fr.fr_apply, Fr.fr_apply, ← pow_mul, ← pow_add, Nat.mul_succ,
      add_comm]

end Pow

section Change

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- **Change of the field of a Frobenius point.** -/
theorem exists_pt_change (Fq : Type) [Field Fq] [Algebra Fq A] {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω]
    (Fr : FrobFam Ω p) {n : ℕ} (hn : 0 < n) (u : A →+* Ω) (hu : ∀ a, Fr.fr n (u a) = u a) {σ : Pi1 A K}
    (hσ : Lefschetz.IsFrobPt A K (Fr.fr n) u σ) (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra Fq Ω']
    (Fr' : FrobFam Ω' p) :
    ∃ u' : A →+* Ω', Lefschetz.IsFrobPt A K (Fr'.fr n) u' σ ∧ (∀ a, Fr'.fr n (u' a) = u' a) ∧
      u'.comp (algebraMap Fq A) = algebraMap Fq Ω' := by
  obtain ⟨w, hwu, hwσ⟩ := hσ
  letI : Algebra Fq Ω := (u.comp (algebraMap Fq A)).toAlgebra
  have hpn : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  have hfix : ∀ z : Ω, Fr.fr n z = z → IsIntegral Fq z := fun z hz =>
    ⟨X ^ (p ^ n) - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hpn), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_X, ← Fr.fr_apply, hz, sub_self]⟩
  let u1 : A →+* integralClosure Fq Ω := u.codRestrict (integralClosure Fq Ω) fun a => hfix _ (hu a)
  have hu1 : (algebraMap (integralClosure Fq Ω) Ω).comp u1 = u := RingHom.ext fun _ => rfl
  have hintW : ∀ b : proChart A K A, IsIntegral Fq (w b) := by
    intro b
    obtain ⟨f, hf, hfb⟩ := integralClosure.isIntegral b
    have h2 : eval₂ u (w b) f = 0 := by
      rw [← hwu, ← Polynomial.hom_eval₂, hfb, map_zero]
    have h3 : IsIntegral (integralClosure Fq Ω) (w b) :=
      ⟨f.map u1, hf.map u1, by rw [eval₂_map, hu1]; exact h2⟩
    exact isIntegral_trans (w b) h3
  let w1 : proChart A K A →+* integralClosure Fq Ω := w.codRestrict (integralClosure Fq Ω) hintW
  let j : integralClosure Fq Ω →ₐ[Fq] Ω' := IsAlgClosed.lift
  refine ⟨(j : integralClosure Fq Ω →+* Ω').comp u1, ⟨(j : integralClosure Fq Ω →+* Ω').comp w1, ?_, fun b => ?_⟩,
    fun a => ?_, ?_⟩
  · refine RingHom.ext fun a => ?_
    show j (w1 (algebraMap A _ a)) = j (u1 a)
    congr 1
    exact Subtype.ext (RingHom.congr_fun hwu a)
  · show j (w1 (σ • b)) = Fr'.fr n (j (w1 b))
    rw [Fr'.fr_apply, ← map_pow]
    congr 1
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    show w (σ • b) = w b ^ p ^ n
    rw [hwσ, Fr.fr_apply]
  · show Fr'.fr n (j (u1 a)) = j (u1 a)
    rw [Fr'.fr_apply, ← map_pow]
    congr 1
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    show u a ^ p ^ n = u a
    rw [← Fr.fr_apply, hu]
  · refine RingHom.ext fun c => ?_
    show j (u1 (algebraMap Fq A c)) = algebraMap Fq Ω' c
    rw [← j.commutes c]
    rfl

end Change

section Bridge

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e)

include hq in
theorem wd_isFrobPt_iff (m : ℕ) (u : Rfin Fq K →+* AlgebraicClosure K) (σ : Pi1 (Rfin Fq K) K) :
    WeightDrop.IsFrobPt Fq K m u σ ↔
      Lefschetz.IsFrobPt (Rfin Fq K) K ((FrobFam.ofCharP (AlgebraicClosure K) p).fr (e * m)) u σ := by
  simp only [WeightDrop.IsFrobPt, Lefschetz.IsFrobPt, FrobFam.fr_apply, pow_mul, hq]
  exact Iff.rfl

include hq in
theorem wd_fix {m : ℕ} {u : Rfin Fq K →+* AlgebraicClosure K} (hu : u ∈ WeightDrop.ptSet Fq K m) (a : Rfin Fq K) :
    (FrobFam.ofCharP (AlgebraicClosure K) p).fr (e * m) (u a) = u a := by
  rw [FrobFam.fr_apply, pow_mul, ← hq]
  exact hu.2 a

end Bridge

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_A2 =====
section

/-!
# S4-RankinFamily, file A2: `G` is pure of weight 1 on `A²` (K10)

* `charpoly_F0inf_eq_of_conj`: elements conjugate at every level of the tower have one characteristic polynomial;
* `pow_mem_roots_charpoly`: `α` an eigenvalue of `M` gives `α^k` one of `M^k`;
* `mem_ptSet_Cr`: a point of `A²` over `𝔽_{q^r}` (in `L̄_r`) gives a point of `C_r` (chart `Rfin`) of degree `r`;
* **`pure_A2`** (Katz pp. 23-26 with the space-filling curves): under `GeomMono` (the one named hypothesis on the
  geometric monodromy) and pointwise K8a on `A²`, every eigenvalue `α` of `F(σ⁻¹)` at a Frobenius `σ` of a point of
  degree `m` has `‖α‖² = q^m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a Lefschetz SpaceFillA EtArithB3

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] {e : ℕ}

theorem mem_ptSet_Cr (hq : Fintype.card Fq = p ^ e) (r : ℕ) [hr : Fact (0 < r)] [CharP (LCn Fq r) p]
    (u' : Fq[X][X] →+* AlgebraicClosure (LCn Fq r))
    (hu' : ∀ a, (FrobFam.ofCharP (AlgebraicClosure (LCn Fq r)) p).fr (e * r) (u' a) = u' a)
    (hc : u'.comp (algebraMap Fq Fq[X][X]) = algebraMap Fq (AlgebraicClosure (LCn Fq r)))
    (h0 : u' (FCn Fq r) = 0) :
    (liftB Fq u' h0).comp (eRfin Fq r).toRingEquiv.symm.toRingHom ∈ WeightDrop.ptSet Fq (LCn Fq r) r := by
  refine ⟨RingHom.ext fun c => ?_, fun a => ?_⟩
  · have h3 : ∀ x : BCn Fq r,
        (eRfin Fq r).toRingEquiv.symm.toRingHom ((AlgEquiv.restrictScalars Fq (eRfin Fq r)) x) = x :=
      fun x => (eRfin Fq r).symm_apply_apply x
    rw [RingHom.comp_apply, RingHom.comp_apply, ← ((AlgEquiv.restrictScalars Fq (eRfin Fq r)).commutes c), h3,
      ← Ideal.Quotient.mk_algebraMap, liftB_mk, ← RingHom.comp_apply, hc]
  · rw [RingHom.comp_apply]
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective ((eRfin Fq r).toRingEquiv.symm.toRingHom a)
    rw [← hg, liftB_mk, hq, ← pow_mul, ← FrobFam.fr_apply]
    exact hu' g

end

end RankinFamily
end RamanujanPetersson


end


