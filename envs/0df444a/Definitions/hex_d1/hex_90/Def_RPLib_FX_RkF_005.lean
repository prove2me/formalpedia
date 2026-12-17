-- Prove2me | Definitions.hex_d1.hex_90.Def_RPLib_FX_RkF_005
-- name    : RPLib_FX_RkF_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:23:26.602553+00:00
-- url     : https://prove2.me/theorems/d1905d15-8e1e-510c-8290-d11c326cb2d4
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 005
-- statement:
--   File 005 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_LefO`: S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)
--   * `S4.Def_RP_Lefschetz_Tower3`: S4-Lefschetz, L7d: cohomology over a field, the trace formula and rationality of `L`
--   * `S4.Def_RP_FrobScalar_Grp`: S4-FrobScalar, group part (K8c, Katz Arizona pp.22-23; (A6) of S4H_SPIKE.md (a) K13)
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_EtArith_B3_EmbL`: S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)
--   * `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
--   * `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
--   * `S4.Def_RP_SpaceFill_A_Cnt`: S4-SpaceFill-A, file Cnt: every geometric class is a Frobenius class (counting core)
--   * `S4.Def_RP_SpaceFill_A_Ext`: S4-SpaceFill-A, file Ext: geometric elements of `π₁(A¹)` extend to finite Galois levels
--   * `S4.Def_RP_SpaceFill_A_ChebL`: S4-SpaceFill-A, file ChebL: Chebotarev on `A¹` at one finite level, with values in a finite field
--   * `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
--   * `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
--   * `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_6b.hex_55.Def_RPLib_FX_EtArithC2_001
import Definitions.hex_b6.hex_2d.Def_RPLib_FX_EtArithC2_005
import Definitions.hex_d4.hex_7f.Def_RPLib_FX_EtArithC2_006
import Definitions.hex_37.hex_e6.Def_RPLib_FX_Lisse2D_164

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 005

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Lefschetz_LefO`: S4-Lefschetz, L7f4: the trace formula over coefficient rings free over `ℤ/l^n` (e.g. `O/l^n`)
* `S4.Def_RP_Lefschetz_Tower3`: S4-Lefschetz, L7d: cohomology over a field, the trace formula and rationality of `L`
* `S4.Def_RP_FrobScalar_Grp`: S4-FrobScalar, group part (K8c, Katz Arizona pp.22-23; (A6) of S4H_SPIKE.md (a) K13)
* `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
* `S4.Def_RP_EtArith_B3_EmbL`: S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)
* `S4.Def_RP_EtArith_B3_SepL`: S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization
* `S4.Def_RP_EtArith_B3_SepT`: S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover
* `S4.Def_RP_SpaceFill_A_Cnt`: S4-SpaceFill-A, file Cnt: every geometric class is a Frobenius class (counting core)
* `S4.Def_RP_SpaceFill_A_Ext`: S4-SpaceFill-A, file Ext: geometric elements of `π₁(A¹)` extend to finite Galois levels
* `S4.Def_RP_SpaceFill_A_ChebL`: S4-SpaceFill-A, file ChebL: Chebotarev on `A¹` at one finite level, with values in a finite field
* `S4.Def_RP_FibBound_B_Dec`: S4-FibBound-B, step Dec: irreducible residue polynomial forces a full decomposition group
* `S4.Def_RP_FibBound_B_O6`: S4-FibBound-B, second pass: proof of O6 (primes over `ker f` after localization)
* `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
-/

set_option autoImplicit false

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

section O

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- **The cone terms are free over `Λ`** (`Λ` free over `ℤ/l^n`, local with principal maximal ideal). -/
theorem cone_free_O (l n : ℕ) [Fact l.Prime] (hn : 0 < n) (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ] [Algebra (ZMod (l ^ n)) Λ]
    [Module.Free (ZMod (l ^ n)) Λ] [Module.Finite (ZMod (l ^ n)) Λ]
    {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ}) {a : ℕ} (ha : ϖ ^ a = 0) (ha' : ∀ b < a, ϖ ^ b ≠ 0)
    {Mf : IntermediateField K (AlgebraicClosure K)} (hM : Mf ∈ unramSet (Rfin Fq K) K)
    (hMU : Mf ≤ maxUnram (Rfin Fq K) K)
    {Gf : Type} [Group Gf] [Fintype Gf] (π : Pi1 (Rfin Fq K) K →* Gf)
    (hπM : ∀ σ, π σ = 1 ↔ σ ∈ (IntermediateField.restrict hMU).fixingSubgroup)
    (hπ : IsOpen (π.ker : Set (Pi1 (Rfin Fq K) K)))
    {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] [Module.Free Λ M] [Module.Finite Λ M]
    (τ : Representation Λ Gf M) :
    (Module.Free Λ (Z1 (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq)) ×
        (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K) → M)) ∧
      Module.Finite Λ (Z1 (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq)) ×
        (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K) → M))) ∧
    (Module.Free Λ ((s : BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K)) →
        Z1 (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s)) ∧
      Module.Finite Λ ((s : BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K)) →
        Z1 (τ.comp π) (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s))) := by
  classical
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hΛ : ((l ^ n : ℕ) : Λ) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (l ^ n)) Λ), ZMod.natCast_self, map_zero]
  haveI : CharP (IsLocalRing.ResidueField Λ) l := charP_residue_of_cast hΛ
  have hl0 : (l : K) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := K) hq he hlq 1
    rwa [pow_one] at h1
  have hPicU := picDivU Fq K l hlq
  have hall := CdOne.h2All_geo (Rfin Fq K) Fq he hq (Kummer.perfect_Rfin Fq K) l (isUnit_cast_Rfin hl0) hPicU Λ n
  have hallI : ∀ s, H2All Λ (Pi1 (Rfin Fq K) K)
      (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s) l n :=
    fun s => cone_h3_eq_zero hq he hl0 hPicU (bdryInf Fq K) s Λ n
  haveI := finite_Z1_regRep_geo Fq K hq he l n rfl hlq hM hMU π hπM
  haveI := fun s => finite_Z1_regRep_inertia Fq K hq he l n rfl hlq hM hMU π hπM s
  let b := Module.Free.chooseBasis (ZMod (l ^ n)) Λ
  haveI := finite_Z1_bc b π (pi1geo (Rfin Fq K) K (Fintype.card Fq))
  haveI := fun s => finite_Z1_bc b π (pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s)
  obtain ⟨P⟩ : Nonempty (Sylow l Gf) := inferInstance
  letI : Fintype (P : Subgroup Gf) := Fintype.ofFinite _
  have hρ' := isProj_ρPC_of_sylow π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    hϖ ha ha' hΛ hall hallI hπ (P : Subgroup Gf) P.isPGroup' P.not_dvd_index
  have hPCn := pc_free_finite π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia
    hϖ ha ha' hΛ hall hallI hπ
  haveI := hPCn.1
  haveI := hPCn.2
  have h1 := coinv_free_finite (τ := τ) (hρ' 1).choose_spec
  have h2 := coinv_free_finite (τ := τ) (hρ' 2).choose_spec
  haveI := h1.1
  haveI := h1.2
  haveI := h2.1
  haveI := h2.2
  let e1 := pcIso1 π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia τ hΛ hall hπ
  let e2 := pcIso2 π (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia τ hΛ hallI hπ
  exact ⟨⟨Module.Free.of_equiv e1, Module.Finite.equiv e1⟩, ⟨Module.Free.of_equiv e2, Module.Finite.equiv e2⟩⟩

end O

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Tower3 =====
section

/-!
# S4-Lefschetz, L7d: cohomology over a field, the trace formula and rationality of `L`

For matrices over a field `E` forming a three-term complex `E^r0 -D0-> E^r1 -D1-> E^r2` (`D1 D0 = 0`, `D0` injective)
with a compatible endomorphism `(F0, F1, F2)`:
* `H1E = ker d¹ / im d⁰`, `H2E = coker d¹`, `frobH1`, `frobH2` the induced endomorphisms;
* `euler_E`: `tr F0^m - tr F1^m + tr F2^m = tr(F^m | H²) - tr(F^m | H¹)` for all `m`;
* `rationality` (char 0): a power series `L` with `L(0) = 1` and `L' = L · Σ_k N_(k+1) X^k`,
  `N_m = tr F0^m - tr F1^m + tr F2^m`, satisfies `L · det(1 - F X | H²) = det(1 - F X | H¹)`; such an `L` exists
  (`exists_L`). So `L = det(1 - F X | H¹) / det(1 - F X | H²)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open LinearMap (trace)

section Pow

end Pow

section Field

variable {E : Type*} [Field E] {r0 r1 r2 : ℕ}

variable (D0 : Matrix (Fin r1) (Fin r0) E) (D1 : Matrix (Fin r2) (Fin r1) E) (hD : D1 * D0 = 0)

variable {D0 D1} {F0 : Matrix (Fin r0) (Fin r0) E} {F1 : Matrix (Fin r1) (Fin r1) E}
  {F2 : Matrix (Fin r2) (Fin r2) E} (hF1 : F1 * D0 = D0 * F0) (hF2 : F2 * D1 = D1 * F1)

theorem constantCoeff_charpolyRev {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n E) :
    PowerSeries.constantCoeff (A.charpolyRev : PowerSeries E) = 1 := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]

/-- Solutions of `Y' = -Y U` with `Y(0) = 1` are unique (characteristic `0`). -/
theorem logDeriv_unique' [CharZero E] {Y1 Y2 U : PowerSeries E} (h1 : PowerSeries.constantCoeff Y1 = 1)
    (h2 : PowerSeries.constantCoeff Y2 = 1) (hY1 : PowerSeries.derivative E Y1 = -Y1 * U)
    (hY2 : PowerSeries.derivative E Y2 = -Y2 * U) : Y1 = Y2 := by
  have hu : IsUnit Y2 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, h2]
    exact isUnit_one
  have hu2 : (hu.unit : PowerSeries E) = Y2 := hu.unit_spec
  have hinv : (↑hu.unit⁻¹ : PowerSeries E) * Y2 = 1 := hu.val_inv_mul
  have hZ : PowerSeries.derivative E (Y1 * ↑hu.unit⁻¹) = 0 := by
    rw [Derivation.leibniz, PowerSeries.derivative_inv, hu2, hY2, hY1, smul_eq_mul, smul_eq_mul]
    linear_combination ((↑hu.unit⁻¹ : PowerSeries E) * Y1 * U) * hinv
  have hc : PowerSeries.constantCoeff (↑hu.unit⁻¹ : PowerSeries E) = 1 := by
    have := congrArg PowerSeries.constantCoeff hinv
    rwa [map_mul, h2, mul_one, map_one] at this
  have hZ1 : Y1 * ↑hu.unit⁻¹ = 1 :=
    PowerSeries.derivative.ext (by rw [hZ, PowerSeries.derivative_one]) (by rw [map_mul, h1, hc, mul_one, map_one])
  calc Y1 = Y1 * (↑hu.unit⁻¹ * Y2) := by rw [hinv, mul_one]
    _ = (Y1 * ↑hu.unit⁻¹) * Y2 := by ring
    _ = Y2 := by rw [hZ1, one_mul]

/-- The rationality argument for matrices `A1`, `A2`: with `S = Σ_k (tr A2^(k+1) - tr A1^(k+1)) X^k`, every `L` with
`L(0) = 1`, `L' = L S` satisfies `L · det(1 - A2 X) = det(1 - A1 X)`, and such an `L` exists. -/
theorem rat_core [CharZero E] {n1 n2 : Type*} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    (A1 : Matrix n1 n1 E) (A2 : Matrix n2 n2 E) (S : PowerSeries E)
    (hS : S = PowerSeries.mk (fun k => Matrix.trace (A2 ^ (k + 1))) -
      PowerSeries.mk (fun k => Matrix.trace (A1 ^ (k + 1)))) :
    (∀ L : PowerSeries E, PowerSeries.constantCoeff L = 1 → PowerSeries.derivative E L = L * S →
      L * (A2.charpolyRev : PowerSeries E) = A1.charpolyRev) ∧
    ∃ L : PowerSeries E, PowerSeries.constantCoeff L = 1 ∧ PowerSeries.derivative E L = L * S := by
  have N1 := CP4a.coe_derivative_charpolyRev A1
  have N2 := CP4a.coe_derivative_charpolyRev A2
  refine ⟨fun L hL0 hL => logDeriv_unique' (U := PowerSeries.mk fun k => Matrix.trace (A1 ^ (k + 1))) ?_
    (constantCoeff_charpolyRev A1) ?_ (by rw [PowerSeries.derivative_coe, N1]), ?_⟩
  · rw [map_mul, hL0, constantCoeff_charpolyRev, mul_one]
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hL, hS, PowerSeries.derivative_coe, N2]
    ring
  · have hu : IsUnit (A2.charpolyRev : PowerSeries E) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_charpolyRev]
      exact isUnit_one
    have hu2 : (hu.unit : PowerSeries E) = A2.charpolyRev := hu.unit_spec
    have hinv : (↑hu.unit⁻¹ : PowerSeries E) * A2.charpolyRev = 1 := hu.val_inv_mul
    have hc : PowerSeries.constantCoeff (↑hu.unit⁻¹ : PowerSeries E) = 1 := by
      have := congrArg PowerSeries.constantCoeff hinv
      rwa [map_mul, constantCoeff_charpolyRev, mul_one, map_one] at this
    refine ⟨A1.charpolyRev * ↑hu.unit⁻¹, by rw [map_mul, hc, mul_one, constantCoeff_charpolyRev], ?_⟩
    rw [Derivation.leibniz, PowerSeries.derivative_inv, hu2, smul_eq_mul, smul_eq_mul, hS]
    simp only [PowerSeries.derivative_coe]
    rw [N1, N2]
    linear_combination ((A1.charpolyRev : PowerSeries E) * (↑hu.unit⁻¹ : PowerSeries E) *
      PowerSeries.mk (fun k => Matrix.trace (A2 ^ (k + 1)))) * hinv

end Field

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_FrobScalar_Grp =====
section

/-!
# S4-FrobScalar, group part (K8c, Katz Arizona pp.22-23; (A6) of S4H_SPIKE.md (a) K13)

`scal` (scalars in `GL_n(K)`), Schur `eq_smul_one_of_commute`, `conjPerm` (normaliser → `Perm H`, so `Aut` of a
finite group is finite), the similitude facts (`similitude_of_normalizes`: the normaliser of an irreducible
`G ≤ O(B)/Sp(B)` is in `GO(B)/GSp(B)`), and **`frob_scalar`**: `G` irreducible, finite or `SL_n ≤ G` or
`G = isoSub B` / `isoSub B ⊓ detOne` ⇒ uniform `M > 0`, `φ ^ M = scal u * g`, `g ∈ G`, for `φ` normalising `G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix

noncomputable section

namespace RamanujanPetersson.FrobScalar

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

section Scal

end Scal

section Schur

end Schur

section ConjPerm

end ConjPerm

section Cases

variable [IsAlgClosed K]

/-- `gᵀ A g = A` ⇒ `(g⁻¹)ᵀ A = A g`. -/
theorem invT_mul_of_iso {A : Matrix n n K} {g : Matrix.GeneralLinearGroup n K}
    (h : (g : Matrix n n K)ᵀ * A * g = A) :
    ((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)ᵀ * A = A * g := by
  conv_lhs => rw [← h]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.transpose_one, Matrix.one_mul]

/-- Two `g`-invariant forms `B` (invertible), `B'`: `g` commutes with `B⁻¹ B'`. -/
theorem commute_of_inv_forms {B B' : Matrix n n K} (hu : IsUnit B.det) {g : Matrix.GeneralLinearGroup n K}
    (h1 : (g : Matrix n n K)ᵀ * B * g = B) (h2 : (g : Matrix n n K)ᵀ * B' * g = B') :
    (g : Matrix n n K) * (B⁻¹ * B') = (B⁻¹ * B') * g := by
  have e1 := invT_mul_of_iso h1
  have e2 := invT_mul_of_iso h2
  calc (g : Matrix n n K) * (B⁻¹ * B') = (B⁻¹ * (B * g)) * (B⁻¹ * B') := by
        rw [Matrix.nonsing_inv_mul_cancel_left (A := B) (g : Matrix n n K) hu]
    _ = (B⁻¹ * (((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)ᵀ * B)) * (B⁻¹ * B') := by rw [e1]
    _ = B⁻¹ * (((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)ᵀ * (B * (B⁻¹ * B'))) := by
        simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (((g⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K)ᵀ * B') := by
        rw [Matrix.mul_nonsing_inv_cancel_left (A := B) B' hu]
    _ = (B⁻¹ * B') * g := by rw [e2, Matrix.mul_assoc]

end Cases

end RamanujanPetersson.FrobScalar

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

/-- `O_A` is `π₁(A)`-invariant over `A` (copy of `CP4a.isInvariant_proChart` at `R0 = A`). -/
theorem isInvariant_O : Algebra.IsInvariant A (proChart A K A) (Pi1 A K) := by
  refine ⟨fun b hb => ?_⟩
  have hfix : ∀ σ : Pi1 A K, σ (b : maxUnram A K) = b := fun σ => congrArg Subtype.val (hb σ)
  obtain ⟨k, hk⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := K) (K := maxUnram A K) (b : maxUnram A K)).2 hfix
  have hint : IsIntegral A k := by
    have hb' : IsIntegral A (b : maxUnram A K) := b.2
    rw [← hk] at hb'
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K (maxUnram A K))
      (algebraMap K (maxUnram A K)).injective).1 hb'
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨a, Subtype.ext ?_⟩
  show algebraMap A (maxUnram A K) a = b
  rw [IsScalarTower.algebraMap_apply A K (maxUnram A K), ha]
  exact hk

/-- The decomposition group of `Q` surjects onto `Aut((O_A ⧸ Q)/(A ⧸ Q ∩ A))` (local copy of
`CP4a.exists_stab_of_algEquiv` at `R0 = A`, to keep the import chain short). -/
theorem exists_stab (Q : Ideal (proChart A K A)) [Q.IsPrime]
    (σ' : (proChart A K A ⧸ Q) ≃ₐ[A ⧸ Q.under A] (proChart A K A ⧸ Q)) :
    ∃ δ : Pi1 A K, δ • Q = Q ∧ ∀ b, Ideal.Quotient.mk Q (δ • b) = σ' (Ideal.Quotient.mk Q b) := by
  letI : TopologicalSpace (proChart A K A) := ⊥
  haveI : DiscreteTopology (proChart A K A) := ⟨rfl⟩
  haveI : ContinuousSMul (Pi1 A K) (proChart A K A) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    refine Subgroup.isOpen_mono (H₁ := fixElt A K (x : maxUnram A K)) (fun σ hσ => ?_) (fixElt_isOpen A K _)
    exact Subtype.ext hσ
  haveI := isInvariant_O (A := A) (K := K)
  obtain ⟨⟨δ, hδ⟩, hδσ⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Pi1 A K) (Q.under A) Q σ'
  refine ⟨δ, hδ, fun b => ?_⟩
  rw [← hδσ]
  rfl

end Act

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbL =====
section

/-!
# S4-EtArith-B3 (E), step EmbL: lifting automorphisms of residue images (finite level)

* `rangeAutG`, `resAutG`, **`exists_lift_fin`**: for a finite group `G` acting on `R` with
  `Algebra.IsInvariant A R G`, a ring map `φ : R → T` into a domain and a ring automorphism `τ` of `T`
  preserving `φ(R)` and fixing `φ(A)`, some `g ∈ G` has `φ (g • y) = τ (φ y)` (Mathlib's
  `Ideal.Quotient.stabilizerHom_surjective`);
* `splits_minpoly_O0`, `aeval_minpoly_O0`: for `L0` Galois over `K`, `minpoly A y` splits in
  `integralClosure A L0`;
* `aeval_psi_minpoly`, **`mem_range_of_aeval`**: for `ψ0 : integralClosure A L0 → Ω` compatible with
  `A → B → L → Ω`, every root in `Ω` of `minpoly A y` (pushed to `L`) is in the range of `ψ0`;
  `algHom_mem_range`: so `σ (ψ0 y) ∈ range ψ0` for every `L`-algebra map `σ : Ω → Ω`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section LiftFin

variable {A R T : Type} [CommRing A] [CommRing R] [Algebra A R] [CommRing T] [IsDomain T]
  (G : Type) [Group G] [Finite G] [MulSemiringAction G R] [SMulCommClass G A R]
  [Algebra.IsInvariant A R G]

/-- `τ` on the subring `φ.range`. -/
def rangeAutG (φ : R →+* T) (τ : T ≃+* T) (h1 : ∀ y, τ (φ y) ∈ φ.range)
    (h2 : ∀ y, τ.symm (φ y) ∈ φ.range) : φ.range ≃+* φ.range where
  toFun y := ⟨τ y, by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 y.2
    rw [← hb]
    exact h1 b⟩
  invFun y := ⟨τ.symm y, by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 y.2
    rw [← hb]
    exact h2 b⟩
  left_inv y := Subtype.ext (τ.symm_apply_apply _)
  right_inv y := Subtype.ext (τ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul τ _ _)
  map_add' x y := Subtype.ext (map_add τ _ _)

theorem quotientKerEquivRange_mk' (φ : R →+* T) (b : R) :
    ((RingHom.quotientKerEquivRange φ (Ideal.Quotient.mk _ b) : φ.range) : T) = φ b := rfl

/-- The automorphism of `R ⧸ ker φ` induced by `τ`. -/
def resAutG (φ : R →+* T) (τ : T ≃+* T) (h1 : ∀ y, τ (φ y) ∈ φ.range)
    (h2 : ∀ y, τ.symm (φ y) ∈ φ.range) (hA : ∀ a, τ (φ (algebraMap A R a)) = φ (algebraMap A R a)) :
    (R ⧸ RingHom.ker φ) ≃ₐ[A ⧸ (RingHom.ker φ).under A] (R ⧸ RingHom.ker φ) :=
  AlgEquiv.ofRingEquiv (f := ((RingHom.quotientKerEquivRange φ).trans (rangeAutG φ τ h1 h2)).trans
    (RingHom.quotientKerEquivRange φ).symm) (fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
      apply Subtype.ext
      show τ ((RingHom.quotientKerEquivRange φ (Ideal.Quotient.mk _ (algebraMap A R a)) :
          φ.range) : T) = _
      rw [quotientKerEquivRange_mk', hA]
      rfl)

theorem resAutG_mk (φ : R →+* T) (τ : T ≃+* T) (h1 : ∀ y, τ (φ y) ∈ φ.range)
    (h2 : ∀ y, τ.symm (φ y) ∈ φ.range) (hA : ∀ a, τ (φ (algebraMap A R a)) = φ (algebraMap A R a))
    (b : R) :
    ((RingHom.quotientKerEquivRange φ (resAutG φ τ h1 h2 hA (Ideal.Quotient.mk _ b)) : φ.range) : T) =
      τ (φ b) := by
  show ((RingHom.quotientKerEquivRange φ ((RingHom.quotientKerEquivRange φ).symm
    (rangeAutG φ τ h1 h2 (RingHom.quotientKerEquivRange φ (Ideal.Quotient.mk _ b)))) : φ.range) : T) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- **Lift** of `τ` to the decomposition group of `ker φ` (finite `G`). -/
theorem exists_lift_fin (φ : R →+* T) (τ : T ≃+* T) (h1 : ∀ y, τ (φ y) ∈ φ.range)
    (h2 : ∀ y, τ.symm (φ y) ∈ φ.range) (hA : ∀ a, τ (φ (algebraMap A R a)) = φ (algebraMap A R a)) :
    ∃ g : G, ∀ y, φ (g • y) = τ (φ y) := by
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨⟨g, hg⟩, hgσ⟩ := Ideal.Quotient.stabilizerHom_surjective G ((RingHom.ker φ).under A)
    (RingHom.ker φ) (resAutG φ τ h1 h2 hA)
  refine ⟨g, fun y => ?_⟩
  have hq : Ideal.Quotient.mk (RingHom.ker φ) (g • y) =
      resAutG φ τ h1 h2 hA (Ideal.Quotient.mk (RingHom.ker φ) y) := by
    rw [← hgσ]
    rfl
  have h := congrArg (fun z => ((RingHom.quotientKerEquivRange φ z : φ.range) : T)) hq
  rw [quotientKerEquivRange_mk', resAutG_mk] at h
  exact h

end LiftFin

section Roots

end Roots

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_SepL =====
section

/-!
# S4-EtArith-B3 (E), step SepL: Galois residue extensions over a localization

`L0` a finite Galois subextension of `K̄/K` unramified over `A` (`IsUnramifiedSub A K L0`), `Rp` a
Dedekind subring of `K` containing `A` (in use: the localization of `A` at a height-one prime).
* `iO`: the inclusion `integralClosure A L0 → integralClosure Rp L0`, `Gal(L0/K)`-equivariant;
* `inertia_S_eq_bot`: every inertia group of `Gal(L0/K)` on `integralClosure Rp L0` is trivial;
* `isGaloisGroup_S`: `Gal(L0/K)` is a Galois group of `integralClosure Rp L0` over `Rp`;
* **`isGalois_quot_S`**: for `Q` maximal over a maximal `p ⊂ Rp`, the residue extension is Galois
  (SepD: finite flat with trivial inertia);
* `exists_sep_poly`: a lift `G' ∈ Rp[X]` of a separable residue polynomial with `G'(s) ∈ Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson
open scoped Pointwise

section SepL

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

instance isScalarTower_A_Rp_L0 : IsScalarTower A Rp L0 :=
  IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A K L0 a]
    rfl

/-- The inclusion of integral closures `integralClosure A L0 → integralClosure Rp L0`. -/
def iO : integralClosure A L0 →+* integralClosure Rp L0 where
  toFun x := ⟨(x : L0), IsIntegral.tower_top (A := Rp) x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coe_iO (x : integralClosure A L0) : ((iO L0 Rp x : integralClosure Rp L0) : L0) = x := rfl

theorem iO_smul (σ : L0 ≃ₐ[K] L0) (x : integralClosure A L0) : iO L0 Rp (σ • x) = σ • iO L0 Rp x :=
  rfl

theorem iO_algebraMap (a : A) :
    iO L0 Rp (algebraMap A (integralClosure A L0) a) =
      algebraMap Rp (integralClosure Rp L0) (algebraMap A Rp a) := by
  apply Subtype.ext
  rw [coe_iO]
  change algebraMap A L0 a = algebraMap Rp L0 (algebraMap A Rp a)
  exact IsScalarTower.algebraMap_apply A Rp L0 a

/-- Inertia groups on `integralClosure Rp L0` are trivial when `L0` is unramified over `A`. -/
theorem inertia_S_eq_bot (hU : IsUnramifiedSub A K L0) (Q : Ideal (integralClosure Rp L0))
    [Q.IsPrime] : Q.inertia (L0 ≃ₐ[K] L0) = ⊥ := by
  have hQ0 := hU (Q.comap (iO L0 Rp)) (Ideal.comap_isPrime _ _)
  rw [eq_bot_iff]
  intro σ hσ
  rw [← hQ0]
  refine AddSubgroup.mem_inertia.mpr fun x => ?_
  show iO L0 Rp (σ • x - x) ∈ Q
  rw [map_sub, iO_smul]
  exact AddSubgroup.mem_inertia.mp hσ _

variable [FiniteDimensional K L0] [IsGalois K L0] [IsDedekindDomain Rp]

theorem isGaloisGroup_S : IsGaloisGroup (L0 ≃ₐ[K] L0) Rp (integralClosure Rp L0) := by
  haveI : IsFractionRing (integralClosure Rp L0) L0 :=
    integralClosure.isFractionRing_of_finite_extension K L0
  exact IsGaloisGroup.of_isFractionRing (L0 ≃ₐ[K] L0) Rp (integralClosure Rp L0) K L0

end SepL

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_SepT =====
section

/-!
# S4-EtArith-B3 (E), step SepT: separability of the residue points of an unramified cover

`B = A/P` (`hP : a ∈ P ↔ a ↦ 0 in B`), `L = Frac B`, `Rp ⊂ K` the localization of `A` at `P`, assumed
Dedekind (a DVR in use). For `L0 ∈ unramSet A K` and a ring map `ψ : integralClosure A L0 → Ω` into a
field over `L`, compatible with `A → B → L` (`hψ`):
* `thetaP`: `A_P → L`, killing the maximal ideal (`thetaP_maximal`), `thetaBar : A_P/p → L`;
* `isSeparable_of_le_ker`: if `ker ψ ⊇ Q ∩ O_{L0}` for a maximal `Q ⊂ integralClosure Rp L0`, every `ψ y`
  is separable over `L` (SepL + clearing denominators: `integerNormalization`);
* **`isSeparable_psi`**: every `ψ y` is separable over `L` (translate `Q` by `Gal(L0/K)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson

section SepT

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp]

include hP

theorem algebraMap_AL_ne_zero {a : A} (ha : a ∉ P) :
    algebraMap B L (algebraMap A B a) ≠ 0 := by
  rw [map_ne_zero_iff _ (IsFractionRing.injective B L)]
  exact fun h => ha ((hP a).2 h)

/-- `A_P → L` through `B = A/P`. -/
def thetaP : Rp →+* L :=
  IsLocalization.lift (M := P.primeCompl) (S := Rp) (g := (algebraMap B L).comp (algebraMap A B))
    fun s => isUnit_iff_ne_zero.2 (algebraMap_AL_ne_zero P hP s.2)

theorem thetaP_algebraMap (a : A) :
    thetaP P hP Rp (algebraMap A Rp a) = algebraMap B L (algebraMap A B a) :=
  IsLocalization.lift_eq _ a

/-- `A_P / p → L` for an ideal `p` killed by `thetaP`. -/
def thetaBar (p : Ideal Rp) (hp : ∀ x ∈ p, thetaP (L := L) P hP Rp x = 0) : Rp ⧸ p →+* L :=
  Ideal.Quotient.lift p (thetaP P hP Rp) hp

theorem thetaBar_mk_algebraMap (p : Ideal Rp) (hp : ∀ x ∈ p, thetaP (L := L) P hP Rp x = 0) (a : A) :
    thetaBar P hP Rp p hp (Ideal.Quotient.mk p (algebraMap A Rp a)) =
      algebraMap B L (algebraMap A B a) := by
  rw [thetaBar, Ideal.Quotient.lift_mk, thetaP_algebraMap]

theorem thetaP_maximal [IsLocalRing Rp] (x : Rp) (hx : x ∈ IsLocalRing.maximalIdeal Rp) :
    thetaP (L := L) P hP Rp x = 0 := by
  obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.surj P.primeCompl x
  have ha : a ∈ P := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Rp P a ‹_›]
    change algebraMap A Rp a ∈ _
    rw [← hy]
    exact Ideal.mul_mem_right _ _ hx
  have h1 := congrArg (thetaP (L := L) P hP Rp) hy
  rw [map_mul, thetaP_algebraMap, thetaP_algebraMap, (hP a).1 ha, map_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_right (algebraMap_AL_ne_zero (L := L) P hP s.2)

end SepT

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_SpaceFill_A_Cnt =====
section

/-!
# S4-SpaceFill-A, file Cnt: every geometric class is a Frobenius class (counting core)

For a function field `E / Fq`, Galois over `K = RatFunc Fq` with group `G`, and `g ∈ G` put
`N(g) = #{y : Rfin E → L | y ∘ g = Frob^m ∘ y}`. S3-ZetaSB gives `|G| q^m ≤ Σ_g N(g)` (`card_gal_mul_le_sum`),
`N(g) = 0` when `g` moves the constants (`fix_const_of_twist`), and the twisted Stepanov bound
`N(g) ≤ ℓ₀ (q^m + (2 g_E + 1) q^(m/2))` (`card_twisted_le`); also `|G| = ℓ₀ · |ker constRes|`.
Hence `N(g₀) > 0` for **every** `g₀` trivial on the constants, once `q^(m/2) > |G| (2 g_E + 1)`.
This is the Chebotarev theorem for `E / K` in the form needed by S4-SpaceFill-A.
* `count_pos`: the bookkeeping; `exists_twisted_pt`: the statement at one level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.SpaceFillA

open ZetaSB RR

/-- Bookkeeping: if every `N g ≤ ℓ₀ (Q₀² + c Q₀)`, `N` vanishes off `p0`, and the total is at least `|G| Q₀²` with
`|G| = ℓ₀ #p0`, then no `N g₀` with `p0 g₀` vanishes once `Q₀ > |G| c`. -/
theorem count_pos {G : Type*} [Fintype G] (N : G → ℕ) (p0 : G → Prop) [DecidablePred p0] (ℓ0 Q0 c : ℕ)
    (hU : ∀ g, N g ≤ ℓ0 * (Q0 ^ 2 + c * Q0)) (h0 : ∀ g, ¬ p0 g → N g = 0)
    (hG : Fintype.card G * Q0 ^ 2 ≤ ∑ g, N g)
    (hG0 : Fintype.card G = ℓ0 * (Finset.univ.filter p0).card) (hbig : Fintype.card G * c < Q0) (g0 : G)
    (hg0 : p0 g0) : 0 < N g0 := by
  classical
  rcases Nat.eq_zero_or_pos (N g0) with hz | hz
  swap
  · exact hz
  exfalso
  have hcG : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨g0⟩
  have hℓ : 0 < ℓ0 := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hG0; omega
  have hmem : g0 ∈ Finset.univ.filter p0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hg0⟩
  have h1 : ∑ g, N g = ∑ g ∈ (Finset.univ.filter p0).erase g0, N g := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_).symm
    by_cases hgg : g = g0
    · rw [hgg, hz]
    · exact h0 g fun hp => hg (Finset.mem_erase.2 ⟨hgg, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩)
  have h2 : ∑ g ∈ (Finset.univ.filter p0).erase g0, N g ≤
      ((Finset.univ.filter p0).erase g0).card * (ℓ0 * (Q0 ^ 2 + c * Q0)) := by
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun g _ => hU g
  rw [Finset.card_erase_of_mem hmem] at h2
  obtain ⟨a, ha⟩ : ∃ a, (Finset.univ.filter p0).card = a + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨g0, hmem⟩).ne'
  rw [ha] at h2 hG0
  rw [Nat.add_sub_cancel] at h2
  rw [hG0] at hG hbig
  rw [← h1] at h2
  have h3 : ℓ0 * ((a + 1) * Q0 ^ 2) ≤ ℓ0 * (a * (Q0 ^ 2 + c * Q0)) := by
    calc ℓ0 * ((a + 1) * Q0 ^ 2) = ℓ0 * (a + 1) * Q0 ^ 2 := by ring
      _ ≤ ∑ g, N g := hG
      _ ≤ a * (ℓ0 * (Q0 ^ 2 + c * Q0)) := h2
      _ = _ := by ring
  have h4 : (a + 1) * Q0 ^ 2 ≤ a * (Q0 ^ 2 + c * Q0) := Nat.le_of_mul_le_mul_left h3 hℓ
  have hQ0 : 0 < Q0 := by omega
  have h5 : Q0 * Q0 ≤ (a * c) * Q0 := by nlinarith
  have h6 : Q0 ≤ a * c := Nat.le_of_mul_le_mul_right h5 hQ0
  have h7 : a * c ≤ ℓ0 * (a + 1) * c := Nat.mul_le_mul_right c (by nlinarith)
  omega

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]
variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- **Chebotarev, counting core**: every `g₀ ∈ Gal(E/K)` trivial on the constants is a degree-`m` Frobenius. -/
theorem exists_twisted_pt [IsGalois (RatFunc Fq) E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (k Q0 m : ℕ) (hm : m ≠ 0) (hQ0def : Q0 = p ^ k)
    (hq : Fintype.card Fq ^ m = Q0 ^ 2) (hℓ : finrank Fq (Places.constField Fq E) ∣ m)
    (hL : m * (finrank Fq[X] (Places.Rfin Fq E)).factorial ∣ finrank Fq L)
    (P0 : Places.Place Fq E) (hP0 : P0.deg = ellF Fq E 0)
    (hQ0 : (genusF Fq E + ellF Fq E 0) ^ 2 < ellF Fq E 0 ^ 2 * Q0)
    (hbig : Nat.card (E ≃ₐ[RatFunc Fq] E) * (2 * genusF Fq E + 1) < Q0)
    (g0 : E ≃ₐ[RatFunc Fq] E) (hg0 : g0 ∈ (constRes Fq E).ker) :
    ∃ y : Places.Rfin Fq E →ₐ[Fq] L, ∀ b, y (g0 • b) = y b ^ Fintype.card Fq ^ m := by
  classical
  haveI : CharP Fq p := (Algebra.charP_iff Fq E p).mpr inferInstance
  letI : Fintype (E ≃ₐ[RatFunc Fq] E) := Fintype.ofFinite _
  haveI : Finite (Places.Rfin Fq E →ₐ[Fq] L) :=
    finite_algHom_of_pow (fun N hN => Places.X_pow_ne_self Fq E hN) L
  letI : Fintype (Places.Rfin Fq E →ₐ[Fq] L) := Fintype.ofFinite _
  set φ : L →ₐ[Fq] L := FiniteField.frobeniusAlgHom Fq L ^ m with hφdef
  have hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m) := frob_pow_apply L m
  have hφ' : ∀ x, φ x = x ^ (Q0 ^ 2) := fun x => by rw [hφ, hq]
  set N : (E ≃ₐ[RatFunc Fq] E) → ℕ := fun g =>
    (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card with hN
  have hU : ∀ g, N g ≤ ellF Fq E 0 * (Q0 ^ 2 + (2 * genusF Fq E + 1) * Q0) := fun g =>
    card_twisted_le L g p k Q0 hQ0def φ hφ' P0 hP0 hQ0
  have h0 : ∀ g, ¬ (g ∈ (constRes Fq E).ker) → N g = 0 := by
    intro g hg
    by_contra hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hy
    exact hg ((mem_ker_constRes g).mpr fun c => fix_const_of_twist L hℓ g φ hφ y hy.2 c)
  have hG : Fintype.card (E ≃ₐ[RatFunc Fq] E) * Q0 ^ 2 ≤ ∑ g, N g := by
    rw [← hq]; exact card_gal_mul_le_sum L p m hm hL φ hφ
  have hG0 : Fintype.card (E ≃ₐ[RatFunc Fq] E) =
      ellF Fq E 0 * (Finset.univ.filter (· ∈ (constRes Fq E).ker)).card := by
    rw [← Nat.card_eq_fintype_card, card_gal_eq, RR.ellF_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card] at hbig
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (count_pos N (· ∈ (constRes Fq E).ker) (ellF Fq E 0) Q0
    (2 * genusF Fq E + 1) hU h0 hG hG0 hbig g0 hg0)
  rw [Finset.mem_filter] at hy
  refine ⟨y, fun b => ?_⟩
  rw [← hφ]
  exact congrArg (fun u : Places.Rfin Fq E →ₐ[Fq] L => u b) hy.2

end FF

end RamanujanPetersson.SpaceFillA


end

-- ===== S4.Def_RP_SpaceFill_A_Ext =====
section

/-!
# S4-SpaceFill-A, file Ext: geometric elements of `π₁(A¹)` extend to finite Galois levels

Let `L ≤ K_U` be a finite Galois level over `K = RatFunc k'` and `ι : L → E` a `K`-embedding into a finite Galois
extension `E/K` (possibly ramified, with larger constants). Every `γ ∈ π₁^geo` gives `g ∈ Gal(E/K)` that is trivial
on the constants of `E` and restricts to `γ|_L` (`exists_ext_geo`). The constants of `E` embed in `K_U`
(`mem_maxUnram_of_isConst`), and `γ` fixes them.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.SpaceFillA

noncomputable section

open GalCover CurveCoh Lefschetz ZetaSB

variable (k' : Type) [Field k'] [Fintype k'] [DecidableEq (RatFunc k')]
variable {E : Type} [Field E] [Algebra k' E] [Algebra k'[X] E] [Algebra (RatFunc k') E]
  [IsScalarTower k'[X] (RatFunc k') E] [IsScalarTower k' k'[X] E] [FunctionField k' E]
  [Algebra.IsSeparable (RatFunc k') E]

/-- An element of a finite extension of `k'` is a constant for every `q = p ^ e`. -/
theorem isConst_of_finite {κ : Type} [Field κ] [Finite κ] {p : ℕ} [Fact p.Prime] [CharP κ p] (e : ℕ)
    (c : κ) : IsConst (p ^ e) c := by
  letI : Fintype κ := Fintype.ofFinite κ
  obtain ⟨n, -, hn⟩ := FiniteField.card κ p
  refine ⟨(n : ℕ), n.pos, ?_⟩
  have h1 : (p ^ e) ^ (n : ℕ) = Fintype.card κ ^ e := by rw [hn, ← pow_mul, ← pow_mul, mul_comm]
  rw [h1]
  exact FiniteField.pow_card_pow e c

/-- **Extension of geometric elements** to a finite Galois level `E`, trivially on the constants of `E`. -/
theorem exists_ext_geo [IsGalois (RatFunc k') E] {p : ℕ} [hp : Fact p.Prime] [CharP k' p] {e : ℕ} (he : 0 < e)
    {L : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k'))} [FiniteDimensional (RatFunc k') L]
    [Normal (RatFunc k') L] (hLU : L ≤ maxUnram k'[X] (RatFunc k')) (ι : L →ₐ[RatFunc k'] E)
    {γ : Pi1 k'[X] (RatFunc k')} (hγ : γ ∈ pi1geo k'[X] (RatFunc k') (p ^ e)) :
    ∃ g ∈ (constRes k' E).ker, ∀ x : L, g (ι x) = ι (resPt k'[X] (RatFunc k') hLU γ x) := by
  haveI : CharP (RatFunc k') p := charP_of_injective_algebraMap (algebraMap k' (RatFunc k')).injective p
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap k' E).injective p
  -- an embedding `j : E → K̄` with `j ∘ ι` the inclusion of `L`
  obtain ⟨j, hj⟩ : ∃ j : E →ₐ[RatFunc k'] AlgebraicClosure (RatFunc k'), ∀ x : L, j (ι x) = x := by
    letI : Algebra L E := ι.toRingHom.toAlgebra
    haveI : IsScalarTower (RatFunc k') L E := IsScalarTower.of_algHom ι
    haveI : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := RatFunc k') L
    let j0 : E →ₐ[L] AlgebraicClosure (RatFunc k') := IsAlgClosed.lift
    exact ⟨j0.restrictScalars (RatFunc k'), fun x => j0.commutes x⟩
  letI : Algebra E (AlgebraicClosure (RatFunc k')) := j.toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc k') E (AlgebraicClosure (RatFunc k')) := IsScalarTower.of_algHom j
  let γ' : AlgebraicClosure (RatFunc k') ≃ₐ[RatFunc k'] AlgebraicClosure (RatFunc k') :=
    AlgEquiv.liftNormal γ (AlgebraicClosure (RatFunc k'))
  have hγ' : ∀ x : maxUnram k'[X] (RatFunc k'), γ' (x : AlgebraicClosure (RatFunc k')) = (γ x :) := fun x =>
    AlgEquiv.liftNormal_commutes γ (AlgebraicClosure (RatFunc k')) x
  have hg : ∀ x : E, j (γ'.restrictNormal E x) = γ' (j x) := fun x => AlgEquiv.restrictNormal_commutes γ' E x
  refine ⟨γ'.restrictNormal E, (mem_ker_constRes _).2 fun c => ?_, fun x => ?_⟩
  · apply j.toRingHom.injective
    show j (γ'.restrictNormal E (c : E)) = j c
    rw [hg]
    haveI : CharP (Places.constField k' E) p :=
      charP_of_injective_algebraMap (algebraMap k' (Places.constField k' E)).injective p
    have hc : IsConst (p ^ e) (j (c : E)) :=
      ((isConst_of_finite e c).map (algebraMap (Places.constField k' E) E)).map j
    have hcU : j (c : E) ∈ maxUnram k'[X] (RatFunc k') := Kummer.mem_maxUnram_of_isConst k'[X] he hc
    have h1 := hγ ⟨j (c : E), hcU⟩ (by
      obtain ⟨n, hn, h⟩ := hc
      exact ⟨n, hn, Subtype.ext h⟩)
    have h2 := hγ' ⟨j (c : E), hcU⟩
    rw [h1] at h2
    exact h2
  · apply j.toRingHom.injective
    show j (γ'.restrictNormal E (ι x)) = j (ι _)
    rw [hg, hj, hj, resPt_apply]
    exact hγ' (IntermediateField.inclusion hLU x)

end

end RamanujanPetersson.SpaceFillA


end

-- ===== S4.Def_RP_SpaceFill_A_ChebL =====
section

/-!
# S4-SpaceFill-A, file ChebL: Chebotarev on `A¹` at one finite level, with values in a finite field

For a finite Galois level `L ≤ K_U` of `K = k'(t)` there are `m₀` and `D > 0` such that for all `m ≥ m₀` with `D ∣ m`,
every `γ ∈ π₁^geo` is, on `L`, a degree-`m` Frobenius at some point `y : O_L → Lf` with values in a finite field
(`cheb_level_fin`). Inputs: the Galois closure `GalE k' L n` with a place of degree `ℓ(0)` (S3-ZetaSB
`exists_galE_place`), `exists_ext_geo` and `exists_twisted_pt`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.SpaceFillA

noncomputable section

open GalCover CurveCoh Lefschetz ZetaSB RR

/-- Numerics: along `m = 2 ℓ j` with `j` large the hypotheses of `exists_twisted_pt` hold with `Q₀ = p ^ (r ℓ j)`. -/
theorem cheb_numerics {p r ℓ g G c j : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ)
    (hj : (g + ℓ) ^ 2 + G * c + 1 ≤ j) : (g + ℓ) ^ 2 < ℓ ^ 2 * p ^ (r * (ℓ * j)) ∧ G * c < p ^ (r * (ℓ * j)) := by
  have hjr : j ≤ r * (ℓ * j) := by
    calc j = 1 * (1 * j) := by ring
      _ ≤ r * (ℓ * j) := Nat.mul_le_mul hr (Nat.mul_le_mul_right j hℓ)
  have hjQ : j < p ^ (r * (ℓ * j)) := by
    calc j < 2 ^ j := j.lt_two_pow_self
      _ ≤ 2 ^ (r * (ℓ * j)) := Nat.pow_le_pow_right two_pos hjr
      _ ≤ _ := Nat.pow_le_pow_left hp _
  have h2 : p ^ (r * (ℓ * j)) ≤ ℓ ^ 2 * p ^ (r * (ℓ * j)) := Nat.le_mul_of_pos_left _ (by positivity)
  constructor <;> omega

/-- The level statement through a Galois function field `E ⊇ L` with a place of degree `ℓ(0)`. -/
theorem cheb_of_place {p : ℕ} [hp : Fact p.Prime] (k' : Type) [Field k'] [Fintype k'] [CharP k' p]
    [DecidableEq (RatFunc k')] {e : ℕ} (he : 0 < e) {L : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k'))}
    [FiniteDimensional (RatFunc k') L] [IsGalois (RatFunc k') L] (hLU : L ≤ maxUnram k'[X] (RatFunc k'))
    {E : Type} [Field E] [Algebra k' E] [Algebra k'[X] E] [Algebra (RatFunc k') E]
    [IsScalarTower k'[X] (RatFunc k') E] [IsScalarTower k' k'[X] E] [FunctionField k' E]
    [Algebra.IsSeparable (RatFunc k') E] [IsGalois (RatFunc k') E] (ι : L →ₐ[RatFunc k'] E)
    (P0 : Places.Place k' E) (hP0 : P0.deg = ellF k' E 0) :
    ∃ m0 D : ℕ, 0 < D ∧ ∀ m : ℕ, m0 ≤ m → D ∣ m → ∀ γ ∈ pi1geo k'[X] (RatFunc k') (p ^ e),
      ∃ (Lf : Type) (_ : Field Lf) (_ : Algebra k' Lf) (_ : Finite Lf) (y : integralClosure k'[X] L →+* Lf),
        ∀ b, y (resPt k'[X] (RatFunc k') hLU γ • b) = y b ^ Fintype.card k' ^ m := by
  haveI : CharP E p := (Algebra.charP_iff k' E p).mp inferInstance
  obtain ⟨r, -, hcard⟩ := FiniteField.card k' p
  have hℓ1 : 1 ≤ ellF k' E 0 := by rw [← hP0]; exact P0.deg_pos
  refine ⟨2 * ellF k' E 0 * ((genusF k' E + ellF k' E 0) ^ 2 + Nat.card (E ≃ₐ[RatFunc k'] E) * (2 * genusF k' E + 1) + 1),
    2 * ellF k' E 0, by omega, fun m hm hDm γ hγ => ?_⟩
  obtain ⟨j, rfl⟩ := hDm
  have hj := Nat.le_of_mul_le_mul_left hm (by omega)
  obtain ⟨hQ0lt, hbig⟩ := cheb_numerics (p := p) (r := (r : ℕ)) hp.out.two_le r.pos hℓ1 hj
  have hj1 : 0 < j := by omega
  have hm0 : 2 * ellF k' E 0 * j ≠ 0 := by positivity
  have hq : Fintype.card k' ^ (2 * ellF k' E 0 * j) = (p ^ ((r : ℕ) * (ellF k' E 0 * j))) ^ 2 := by
    rw [hcard, ← pow_mul, ← pow_mul]; congr 1; ring
  have hℓm : finrank k' (Places.constField k' E) ∣ 2 * ellF k' E 0 * j := by
    rw [← RR.ellF_zero]; exact Dvd.intro (2 * j) (by ring)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * ellF k' E 0 * j * (finrank k'[X] (Places.Rfin k' E)).factorial := ⟨_, rfl⟩
  haveI : NeZero M := ⟨by rw [hM]; exact mul_ne_zero hm0 (Nat.factorial_ne_zero _)⟩
  have hL : 2 * ellF k' E 0 * j * (finrank k'[X] (Places.Rfin k' E)).factorial ∣
      finrank k' (FiniteField.Extension k' p M) := by rw [FiniteField.finrank_extension, hM]
  obtain ⟨g, hg, hgγ⟩ := exists_ext_geo k' he hLU ι hγ
  obtain ⟨y, hy⟩ := exists_twisted_pt (FiniteField.Extension k' p M) p ((r : ℕ) * (ellF k' E 0 * j)) _
    (2 * ellF k' E 0 * j) hm0 rfl hq hℓm hL P0 hP0 hQ0lt hbig g hg
  haveI : IsScalarTower k' k'[X] L := isScalarTower_of_towers k' k'[X] (RatFunc k') L
  haveI : FunctionField k' L := ‹FiniteDimensional (RatFunc k') L›
  refine ⟨FiniteField.Extension k' p M, inferInstance, inferInstance, inferInstance,
    y.toRingHom.comp (finMap k' ι).toRingHom, fun b => ?_⟩
  have h1 : finMap k' ι (resPt k'[X] (RatFunc k') hLU γ • b) = g • finMap k' ι b :=
    Subtype.ext (hgγ (b : L)).symm
  show y (finMap k' ι (resPt k'[X] (RatFunc k') hLU γ • b)) = y (finMap k' ι b) ^ _
  rw [h1, hy]

/-- **Chebotarev at a finite level** (points with values in a finite field). -/
theorem cheb_level_fin {p : ℕ} [hp : Fact p.Prime] (k' : Type) [Field k'] [Fintype k'] [CharP k' p] {e : ℕ}
    (he : 0 < e) {L : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k'))}
    [FiniteDimensional (RatFunc k') L] [IsGalois (RatFunc k') L] (hLU : L ≤ maxUnram k'[X] (RatFunc k')) :
    ∃ m0 D : ℕ, 0 < D ∧ ∀ m : ℕ, m0 ≤ m → D ∣ m → ∀ γ ∈ pi1geo k'[X] (RatFunc k') (p ^ e),
      ∃ (Lf : Type) (_ : Field Lf) (_ : Algebra k' Lf) (_ : Finite Lf) (y : integralClosure k'[X] L →+* Lf),
        ∀ b, y (resPt k'[X] (RatFunc k') hLU γ • b) = y b ^ Fintype.card k' ^ m := by
  classical
  haveI : FunctionField k' L := ‹FiniteDimensional (RatFunc k') L›
  haveI : IsScalarTower k' k'[X] L := isScalarTower_of_towers k' k'[X] (RatFunc k') L
  obtain ⟨n, P0, hP0⟩ := exists_galE_place k' L
  exact cheb_of_place k' he hLU (closureEmb k' L n) P0 hP0

end

end RamanujanPetersson.SpaceFillA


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

end General

/-! Shortcut instances: elaborating `MulAction.stabilizer (L0 ≃ₐ[K] L0) Q` for
`Q : Ideal (integralClosure Rp L0)` can time out in typeclass search; the four instances below give the
search a direct path and are defeq to the ones it would find. -/
section Shortcut

end Shortcut

section Instance

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (L0 : IntermediateField K (AlgebraicClosure K)) (Rp : Subalgebra A K)

theorem iO_aeval (θ : integralClosure A L0) (F : A[X]) :
    iO L0 Rp (aeval θ F) = aeval (iO L0 Rp θ) (F.map (algebraMap A Rp)) := by
  have hcomp : (iO L0 Rp).comp (algebraMap A (integralClosure A L0)) =
      (algebraMap Rp (integralClosure Rp L0)).comp (algebraMap A Rp) :=
    RingHom.ext (iO_algebraMap L0 Rp)
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂, hcomp]

end Instance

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

theorem iO_comp_algebraMap :
    (iO L0 Rp).comp (algebraMap A (integralClosure A L0)) =
      (algebraMap Rp (integralClosure Rp L0)).comp (algebraMap A Rp) :=
  RingHom.ext fun a => by rw [RingHom.comp_apply, RingHom.comp_apply, iO_algebraMap]
  -- from Def_RP_EtArith_B3_SepL.lean (`iO`, `iO_algebraMap`)

  -- from Mathlib RingTheory.Localization.Ideal
  -- (`IsLocalization.under_map_of_isPrime_disjoint (M) (S) (hI : I.IsPrime) (hM : Disjoint ↑M ↑I) : (I.map _).under R = I`)

  -- `smul_comap_iO` from Def_RP_FibBound_B_Loc.lean

end Generic

  -- `locSub` from Def_RP_FibBound_B_Loc.lean; its `IsLocalization` instance is Mathlib's
  -- `Localization.isLocalization_ofField`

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

variable {Gf : Type} [Group Gf] [Algebra Fq[X][X] k'[X]]

/-- `π₁^geo` written with `#k'` or with `p`. -/
theorem pi1geo_card {A F : Type} [CommRing A] [Field F] [Algebra A F] :
    pi1geo A F (Fintype.card Fq) = pi1geo A F p := by
  obtain ⟨n, -, hn⟩ := FiniteField.card Fq p
  rw [hn, pi1geo_pow A F p n.pos]

end Image

end RamanujanPetersson.FibBoundB

end

end


