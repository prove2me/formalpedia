-- Prove2me | Definitions.hex_74.hex_40.Def_RPLib_FX_RkF_018
-- name    : RPLib_FX_RkF_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T00:46:15.16672+00:00
-- url     : https://prove2.me/theorems/744016b2-df21-5276-88c3-f2dc58b50032
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 018
-- statement:
--   File 018 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Lefschetz_OTrace`: S4-Lefschetz, L7f7: the `λ`-adic trace formula and rationality of `L(U, M, t)` over `E = Frac O`
--   * `S4.Def_RP_WeightDrop_PtS`: S4-Degeneration, WD-PtS: canonical Lefschetz point sums over `O` (K5, point sums)
--   * `S4.Def_RP_RankinFamily_LAd`: S4-RankinFamily, file LAd: the L-series of `(F ⊗ F^∨)^{⊗k}` on a curve (K10)
--   * `S4.Def_RP_RankinFamily_Main`: S4-RankinFamily, file Main: Rankin on a curve, all Frobenius eigenvalues have one absolute value (K10)
--   * `S4.Def_RP_RankinFamily_PureC`: S4-RankinFamily, file PureC: purity on a curve from pointwise K8a (K10)
--   * `S4.Def_RP_FibBound_B_Trans`: S4-FibBound-B, step Trans: transport of a pull point along isomorphisms of the fields `K_U`
--   * `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
--   * `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
--   * `S4.Def_RP_FibBound_B_Range`: S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)
--   * `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
--   * `S4.Def_RP_SpaceFill_A_ChebA2`: S4-SpaceFill-A, file ChebA2: **Chebotarev on `A²` over a finite field**
--   * `S4.Def_RP_SpaceFill_A_Lemma6`: S4-SpaceFill-A, file Lemma6: **Katz's Lemma 6, case 1** (space-filling curves, finite level)
--   * `S4.Def_RP_SpaceFill_B_Cor7`: S4-SpaceFill-B, file Cor7: **Katz, Space filling curves, Lemma 6 case 2 and Cor. 7**
--   * `S4.Def_RP_RankinFamily_PureR`: S4-RankinFamily, file PureR: purity on the space-filling curve `C_r` from data on `A²` (K10)
--   * `S4.Def_RP_RankinFamily_A2`: S4-RankinFamily, file A2: `G` is pure of weight 1 on `A²` (K10)
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_4b.hex_ae.Def_RPLib_FX_RkF_015
import Definitions.hex_53.hex_77.Def_RPLib_FX_RkF_016
import Definitions.hex_f9.hex_a5.Def_RPLib_FX_RkF_017

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 018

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
* `S4.Def_RP_WeightDrop_PtS`: S4-Degeneration, WD-PtS: canonical Lefschetz point sums over `O` (K5, point sums)
* `S4.Def_RP_RankinFamily_LAd`: S4-RankinFamily, file LAd: the L-series of `(F ⊗ F^∨)^{⊗k}` on a curve (K10)
* `S4.Def_RP_RankinFamily_Main`: S4-RankinFamily, file Main: Rankin on a curve, all Frobenius eigenvalues have one absolute value (K10)
* `S4.Def_RP_RankinFamily_PureC`: S4-RankinFamily, file PureC: purity on a curve from pointwise K8a (K10)
* `S4.Def_RP_FibBound_B_Trans`: S4-FibBound-B, step Trans: transport of a pull point along isomorphisms of the fields `K_U`
* `S4.Def_RP_FibBound_B_LineA`: S4-FibBound-B, step LineA: the slope line over a finite field
* `S4.Def_RP_FibBound_B_Main2`: S4-FibBound-B (route L): **one good line**, geometric form
* `S4.Def_RP_FibBound_B_Range`: S4-FibBound-B, step Range: the good line for a representation with open kernel (geometric form)
* `S4.Def_RP_FibBound_B_Arith`: S4-FibBound-B (route L): **one good line over a finite field**
* `S4.Def_RP_SpaceFill_A_ChebA2`: S4-SpaceFill-A, file ChebA2: **Chebotarev on `A²` over a finite field**
* `S4.Def_RP_SpaceFill_A_Lemma6`: S4-SpaceFill-A, file Lemma6: **Katz's Lemma 6, case 1** (space-filling curves, finite level)
* `S4.Def_RP_SpaceFill_B_Cor7`: S4-SpaceFill-B, file Cor7: **Katz, Space filling curves, Lemma 6 case 2 and Cor. 7**
* `S4.Def_RP_RankinFamily_PureR`: S4-RankinFamily, file PureR: purity on the space-filling curve `C_r` from data on `A²` (K10)
* `S4.Def_RP_RankinFamily_A2`: S4-RankinFamily, file A2: `G` is pure of weight 1 on `A²` (K10)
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
/-- **The `λ`-adic trace formula**: `Ninf m ∈ O` reduces at every level `n + 1` to the Frobenius trace sum. -/
theorem lefschetz_O (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) {φ : Pi1 (Rfin Fq K) K}
    (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∃ R, 0 < R ∧ ∀ rr, R ∣ rr → ∀ x, IsPtSumO Fq K hq F m n rr x →
      T.π (n + 1) ((coneHyp_O Fq K hq he l hlq hT F).Ninf φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹)
        (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) m) = x := by
  obtain ⟨R, hR, h⟩ := trace_level_O Fq K hq he l hlq hT F hφ hm n
  exact ⟨R, hR, fun rr hr x hx => by rw [ConeHyp.π_Ninf]; exact h rr hr x hx⟩

include hq he in
/-- An element of `O` whose reductions are point sums (for arbitrarily divisible auxiliary degrees) is `Ninf m`. -/
theorem eq_Ninf_O (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) {φ : Pi1 (Rfin Fq K) K}
    (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ} (hm : 0 < m) (N : O)
    (hN : ∀ n R, 0 < R → ∃ rr, R ∣ rr ∧ IsPtSumO Fq K hq F m n rr (T.π (n + 1) N)) :
    (coneHyp_O Fq K hq he l hlq hT F).Ninf φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹)
      (trueCompat (bdryInf Fq K) φ⁻¹) m = N :=
  tower_ext_succ _ _ _ fun n => by
    obtain ⟨R, hR, h⟩ := lefschetz_O Fq K hq he l hlq hT F hφ hm n
    obtain ⟨rr, hrr, hx⟩ := hN n R hR
    exact h rr hrr _ hx

end OTrace

end

end Lefschetz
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

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **The Lefschetz number is the canonical point sum**: `Ninf m = ptN F m`. -/
theorem Ninf_eq_ptN (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) {φ : Pi1 (Rfin Fq K) K}
    (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ} (hm : 0 < m) :
    (coneHyp_O Fq K hq he l hlq hT F).Ninf φ⁻¹ (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹)
      (trueCompat (bdryInf Fq K) φ⁻¹) m = ptN Fq K F m :=
  eq_Ninf_O Fq K hq he l hlq hT F hφ hm _ fun n R hR => isPtSumO_ptN Fq K hq he F hφ hm n R hR

end PtS

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_LAd =====
section

/-!
# S4-RankinFamily, file LAd: the L-series of `(F ⊗ F^∨)^{⊗k}` on a curve (K10)

`F` a lisse `O`-tower on `U = Spec Rfin` over `𝔽_q` with `GeomMono` for its geometric monodromy. The `L`-series
`L(U, (F ⊗ F^∨)^{⊗k})` (pushed to `ℂ` by `ι`) has constant term `1`, logarithmic derivative given by the point
sums `ptN`, and coefficients of growth at most `q` (rationality plus `H²_c` pure of weight 2, file H2Ad):
**`exists_L_adPow`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial PowerSeries

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue Lefschetz Rankin WeightDrop SpaceFillB AlgGrpA

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **The `L`-series of `(F ⊗ F^∨)^{⊗k}`**: constant term `1`, `L'/L` from the point sums, growth `≤ q`. -/
theorem exists_L_adPow (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] (ι : E →+* ℂ)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra O Ω] (hΩ : Function.Injective (algebraMap O Ω))
    (hmono : GeomMono (zclosure ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map (glΩ F Ω)))) (k : ℕ) :
    ∃ L : PowerSeries ℂ, constantCoeff L = 1 ∧
      derivative ℂ L = L * PowerSeries.mk (fun m => ι (algebraMap O E (ptN Fq K (adPow F k) (m + 1)))) ∧
      GrowthLE (fun n => coeff n L) (Fintype.card Fq : ℝ) := by
  have : CharZero E := RingHom.charZero ι
  have := nonempty_bdryS (Fq := Fq) (F := K)
  obtain ⟨L, hL0, hL⟩ := exists_L_O Fq K hq he l hlq hT (adPow F k) φ E
  have hrat := (coneHyp_O Fq K hq he l hlq hT (adPow F k)).rationality_E E _ _ _ _ L hL0 hL
  have hk : (fun m => algebraMap O E ((coneHyp_O Fq K hq he l hlq hT (adPow F k)).Ninf φ⁻¹
      (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) (m + 1))) =
      fun m => algebraMap O E (ptN Fq K (adPow F k) (m + 1)) := funext fun m => by
    rw [Ninf_eq_ptN Fq K hq he l hlq hT (adPow F k) hφ (Nat.succ_pos m)]
  rw [hk] at hL
  refine ⟨PowerSeries.map ι L, constantCoeff_map_eq_one ι hL0,
    map_ode (N := fun m => algebraMap O E (ptN Fq K (adPow F k) m)) ι hL, ?_⟩
  refine growthLE_of_rat ι _ _ hrat (Nat.cast_pos.2 Fintype.card_pos) fun γ hγ => ?_
  have hγ' := mem_eigMs ι ((isEigL_iff_isEigM ι (Module.finBasis E _) _ γ).2 hγ)
  rw [norm_eigMs_frobH2_adPow Fq K hq he l hlq hT F hφ E ι Ω hΩ hmono k γ hγ']

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_Main =====
section

/-!
# S4-RankinFamily, file Main: Rankin on a curve, all Frobenius eigenvalues have one absolute value (K10)

Katz pp. 23-26 on a curve `U = Spec Rfin` over `𝔽_q`: `F` a lisse `O`-tower, `GeomMono` for the Zariski closure of
its geometric monodromy in `GL_d(Ω)` (so `H²_c((F ⊗ F^∨)^{⊗2a})` is pure of weight 2, `H2Ad`), and real nonnegative
traces of `F ⊗ F^∨` at all Frobenii (`PosTr`, K8b). Then for a Frobenius `σ0` at a point of degree `d0`, Rankin's
argument (Positive Coefficient Lemma, domination of one Euler factor by `L(U, (F ⊗ F^∨)^{⊗2a})^{d0}`, `a → ∞`) gives
`‖α / β‖ ≤ 1` for all eigenvalues `α, β` of `F(σ0⁻¹)`: **`rankin_curve`**, all eigenvalues have the same absolute
value.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial PowerSeries
open scoped Matrix ComplexOrder

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue Lefschetz Rankin WeightDrop SpaceFillB AlgGrpA

section Series

end Series

section Curve

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Rankin on a curve** (Katz pp. 23-26): under `GeomMono` and `PosTr`, `‖α‖ ≤ ‖β‖` for all eigenvalues `α, β`
of a Frobenius `F(σ0⁻¹)` at a point of degree `d0`. -/
theorem rankin_curve (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] (ι : E →+* ℂ)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra O Ω] (hΩ : Function.Injective (algebraMap O Ω))
    (hmono : GeomMono (zclosure ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map (glΩ F Ω))))
    (hpos : PosTr Fq K F (ι.comp (algebraMap O E))) {d0 : ℕ} (hd0 : 0 < d0)
    {u0 : Rfin Fq K →+* AlgebraicClosure K} (hu0 : u0 ∈ ptSet Fq K d0) {σ0 : Pi1 (Rfin Fq K) K}
    (hσ0 : IsFrobPt Fq K d0 u0 σ0) :
    ∀ α ∈ ((F0inf F σ0⁻¹).map (ι.comp (algebraMap O E))).charpoly.roots,
      ∀ β ∈ ((F0inf F σ0⁻¹).map (ι.comp (algebraMap O E))).charpoly.roots, ‖α‖ ≤ ‖β‖ := by
  generalize hι' : ι.comp (algebraMap O E) = ι' at hpos ⊢
  set A0 := (F0inf F σ0⁻¹).map ι' with hA0
  set B0 := (F0inf F σ0).map ι' with hB0
  have hBA : B0 * A0 = 1 := by
    rw [hA0, hB0, ← Matrix.map_mul, ← F0inf_mul, mul_inv_cancel, F0inf_one, Matrix.map_one _ (map_zero _) (map_one _)]
  set A := (adM A0 B0).charpoly.roots with hA
  have hpow : ∀ j, 1 ≤ j → (A.map fun z => z ^ j).sum =
      ι' (F0inf F (σ0 ^ j)⁻¹).trace * ι' (F0inf F (σ0 ^ j)).trace := by
    intro j hj
    rw [hA, ← trace_pow_eq_sum_roots_C _ j hj, adM_pow, trace_adM, hA0, hB0, ← Matrix.map_pow, ← Matrix.map_pow,
      ← F0inf_pow, ← F0inf_pow, inv_pow, map_trace, map_trace]
  have hreal : ∀ k, 1 ≤ k → ∃ r : ℝ, (A.map fun z => z ^ k).sum = (r : ℂ) := by
    intro k hk
    obtain ⟨r, -, hr⟩ := hpos (d0 * k) (Nat.mul_pos hd0 hk) u0 (mem_ptSet_mul Fq K hu0 k) (σ0 ^ k)
      (isFrobPt_pow Fq K hσ0 k)
    exact ⟨r, by rw [hpow k hk, hr]⟩
  have hqpos : (0 : ℝ) < Fintype.card Fq := Nat.cast_pos.2 Fintype.card_pos
  have key := rankin_stalk A hd0 hreal one_pos hqpos fun a ha => by
    obtain ⟨L, hL0, hL, hG⟩ := exists_L_adPow Fq K hq he l hlq hT F hφ E ι Ω hΩ hmono (2 * a)
    have hL' : derivative ℂ L = L * PowerSeries.mk (fun m => ι' (ptN Fq K (adPow F (2 * a)) (m + 1))) := by
      rw [← hι']; exact hL
    refine ⟨L ^ d0, fun m => (d0 : ℂ) * ι' (ptN Fq K (adPow F (2 * a)) m), ?_,
      derivative_pow_ode (N := fun m => ι' (ptN Fq K (adPow F (2 * a)) m)) hL' d0, fun m hm => ?_, ?_⟩
    · rw [map_pow, hL0, one_pow]
    · rw [eulerLog]
      split_ifs with hdm
      · obtain ⟨j, rfl⟩ := hdm
        have hj : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · subst h0; omega
          · exact h0
        rw [Nat.mul_div_cancel_left j hd0, powerSum_tpow, hpow j hj]
        exact mul_le_mul_of_nonneg_left (le_ptN_adPow Fq K hq he F ι' hpos hφ hu0 hσ0 (by omega) a)
          (Nat.cast_nonneg _)
      · exact mul_nonneg (Nat.cast_nonneg _) (ptN_adPow_nonneg Fq K hq he F ι' hpos hφ (by omega) a)
    · obtain ⟨j, rfl⟩ : ∃ j, d0 = j + 1 := ⟨d0 - 1, by omega⟩
      rw [one_pow, one_mul]
      exact growthLE_pow hqpos.le hG j
  intro α hα β hβ
  obtain ⟨hβ0, hβinv⟩ := isEigM_id_inv hBA ((isEigM_id_iff A0 β).2 hβ)
  have hαβ := (isEigM_id_iff _ _).1 (isEigM_adM (RingHom.id ℂ) ((isEigM_id_iff A0 α).2 hα) hβinv)
  have h1 := key _ hαβ
  rw [one_pow, norm_mul, norm_inv, mul_pow] at h1
  have hβn : 0 < ‖β‖ := norm_pos_iff.2 hβ0
  have h2 : ‖α‖ ^ 2 ≤ ‖β‖ ^ 2 := by
    have h3 : (‖β‖⁻¹) ^ 2 = 1 / ‖β‖ ^ 2 := by rw [inv_pow, one_div]
    rw [h3, mul_one_div, div_le_one (by positivity)] at h1
    exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

end Curve

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_RankinFamily_PureC =====
section

/-!
# S4-RankinFamily, file PureC: purity on a curve from pointwise K8a (K10)

On a curve `U = Spec Rfin` over `𝔽_q`: if `F(σ⁻¹)` satisfies K8a (`K8aMat`, Q = q^m) at every Frobenius `σ` of
every point of degree `m` (`K8aCurve`), then the traces of `F ⊗ F^∨` are real and nonnegative (`posTr_of_k8a`), and
with `GeomMono` Rankin's argument (`rankin_curve`) gives **`pure_curve`**: `‖α‖² = q^{d0}` for every eigenvalue
`α` of `F(σ0⁻¹)` at a point of degree `d0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace RankinFamily

noncomputable section

open Places GalCover CurveCoh CP4a Lefschetz SpaceFillB AlgGrpA

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
/-- **Purity on a curve** (K10 on `U`): under `GeomMono` and pointwise K8a, every eigenvalue `α` of `F(σ0⁻¹)` at a
point of degree `d0` has `‖α‖² = q^{d0}`. -/
theorem pure_curve (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] (ι : E →+* ℂ)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra O Ω] (hΩ : Function.Injective (algebraMap O Ω))
    (hmono : GeomMono (zclosure ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map (glΩ F Ω))))
    (hK8 : K8aCurve Fq K F (ι.comp (algebraMap O E))) {d0 : ℕ} (hd0 : 0 < d0)
    {u0 : Rfin Fq K →+* AlgebraicClosure K} (hu0 : u0 ∈ WeightDrop.ptSet Fq K d0) {σ0 : Pi1 (Rfin Fq K) K}
    (hσ0 : WeightDrop.IsFrobPt Fq K d0 u0 σ0) :
    ∀ α ∈ ((F0inf F σ0⁻¹).map (ι.comp (algebraMap O E))).charpoly.roots,
      ‖α‖ ^ 2 = (Fintype.card Fq : ℝ) ^ d0 := by
  have hsame := rankin_curve Fq K hq he l hlq hT F hφ E ι Ω hΩ hmono
    (posTr_of_k8a Fq K F _ hK8) hd0 hu0 hσ0
  have hQ : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ d0 := pow_pos (Nat.cast_pos.2 Fintype.card_pos) d0
  have hM : IsUnit ((F0inf F σ0⁻¹).map (ι.comp (algebraMap O E))).det :=
    Matrix.isUnit_det_of_left_inverse (map_F0inf_inv_mul Fq K F _ σ0)
  exact norm_sq_eq_of_k8a hQ (hK8 d0 hd0 u0 hu0 σ0 hσ0) hM hsame

end

end RankinFamily
end RamanujanPetersson


end

-- ===== S4.Def_RP_FibBound_B_Trans =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, step Trans: transport of a pull point along isomorphisms of the fields `K_U`

`w : proChart A K A → proChart B L B` is a pull point over `A → B`. Let `i : K_U(A) ≃ K_U(A')`, `k : K_U(B) ≃ K_U(B')`
be ring isomorphisms with `i⁻¹ = j` on `A'` (`j : A' → A`), with `k b` integral over `B'` for `b ∈ B`, and
`k (image of j a) = image of a` for `a ∈ A'` (`A' → B'` another ring map). Then:
* `chartDown`: `i⁻¹` restricted to `proChart A' K' A' → proChart A K A`; `chartUp`: `k` restricted to
  `proChart B L B → proChart B' L' B'`;
* `transW = chartUp ∘ w ∘ chartDown` is a pull point over `A' → B'` (`isPullPt_transW`);
* **`iStar_transW`**: `i_*` of `transW` is the conjugate of `i_*` of `w`.
-/

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh EtArithB3

section Down

end Down

section Up

end Up

section Trans

variable {A K B L A' K' B' L' : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [CommRing A'] [Field K'] [Algebra A' K'] [CommRing B'] [Field L'] [Algebra B' L'] [Algebra A' B']
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (i : maxUnram A K ≃+* maxUnram A' K') (j : A' →+* A)
  (hj : ∀ a, i.symm (algebraMap A' (maxUnram A' K') a) = algebraMap A (maxUnram A K) (j a))
  (k : maxUnram B L ≃+* maxUnram B' L') (hk : ∀ b : B, IsIntegral B' (k (algebraMap B (maxUnram B L) b)))

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsDomain A'] [IsFractionRing A' K']
  [IsIntegrallyClosed A']

/-- **`i_*` of the transported pull point.** -/
theorem iStar_transW (hw' : IsPullPt (transW w i j hj k hk)) (σ : Pi1 B L) (σ' : Pi1 B' L')
    (δ' : Pi1 A' K')
    (h : (∀ y, σ' (k y) = k (σ y)) ∧ ∀ x, i.symm (δ' x) = iStar w hw σ (i.symm x)) :
    iStar (transW w i j hj k hk) hw' σ' = δ' := by
  symm
  refine (eq_iStar_iff (transW w i j hj k hk) hw' σ' δ').2 fun b => Subtype.ext ?_
  have h1 : chartDown i j hj (δ' • b) = iStar w hw σ • chartDown i j hj b := Subtype.ext (h.2 b)
  have h2 : ((σ' • transW w i j hj k hk b : proChart B' L' B') : maxUnram B' L') =
      σ' ((transW w i j hj k hk b : proChart B' L' B') : maxUnram B' L') := rfl
  rw [h2, transW_coe, transW_coe, h1, iStar_spec, h.1]
  rfl

end Trans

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

variable (s : k') [Algebra (A2 K) K[X]] (h1 : algebraMap (A2 K) K[X] = slopeHom K (algebraMap k' K s))
  [Algebra Fq[X][X] k'[X]] (h2 : algebraMap Fq[X][X] k'[X] = lineAr Fq k' s)
  (wg : proChart (A2 K) (FK2 K) (A2 K) →+* proChart K[X] (RatFunc K) K[X]) (hwg : IsPullPt wg)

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

variable (p : ℕ) [Fact p.Prime] (Fq k' K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k'] [Fintype k']
  [CharP k' p] [Field K] [IsAlgClosed K] [Algebra Fq k'] [Algebra Fq K] [Algebra k' K] [IsScalarTower Fq k' K]
  [Algebra.IsAlgebraic Fq K] [Algebra.IsAlgebraic k' K]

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

/-- **Chebotarev on `A²`** (`r` large and divisible). -/
theorem chebA2 {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ} (he : 0 < e)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p] (Fr : FrobFam Ω p) {Gf : Type} [Group Gf]
    (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq)))) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ r : ℕ, r0 ≤ r → N ∣ r → ChebAt p e Fq Fr ρ r := by
  obtain ⟨D⟩ := exists_goodLineData p Fq ρ hρ
  have hπ : IsOpen ((ρ.comp (iStar D.w D.hw)).ker : Set (Pi1 D.k'[X] (RatFunc D.k'))) := by
    rw [← MonoidHom.comap_ker, Subgroup.coe_comap]
    exact (continuous_iStar D.w D.hw).isOpen_preimage _ hρ
  obtain ⟨r0, N, hN, hc⟩ := chebA1 he Fr D.k' (ρ.comp (iStar D.w D.hw)) hπ
  refine ⟨r0, N, hN, fun r hr hNr t ht => ?_⟩
  rw [← D.image_eq_pow he he] at ht
  obtain ⟨u, F, hfix, hF, hct⟩ := hc r hr hNr t ht
  exact ⟨u.comp (lineAr Fq D.k' D.s), iStar D.w D.hw F, fun a => hfix _, D.isFrobPt _ u hF, hct⟩

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_A_Lemma6 =====
section

/-!
# S4-SpaceFill-A, file Lemma6: **Katz's Lemma 6, case 1** (space-filling curves, finite level)

For every `ρ : π₁(A²_{𝔽_q}) → G_f` with open kernel and finite target there are `r0`, `N > 0` such that for
all `r ≥ r0` with `N ∣ r`:
  `ρ(i_* π₁^geo(C_r)) = ρ(π₁^geo(A²))`,
where `C_r : y^(q^r) - y = x (x^(q^r) - x)` and `i_* = iStar (wC Fq hr) (hwC Fq hr)`. "Large and divisible"
is Gabber's correction to Katz Cor. 7.

No open hypothesis is left: Chebotarev on `A²` is `chebA2` (RH for curves from S3-ZetaSB and the good line of
S4-FibBound-B), normality of `C_r` is `isIntegrallyClosed_BCn`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.SpaceFillA

open RamanujanPetersson GalCover CurveCoh EtArithB1 EtArithB3 Lefschetz FibBoundB Polynomial

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p] (Fr : FrobFam Ω p)

include Fr in
/-- **Lemma 6, case 1.** -/
theorem spaceFill_geo_eq (ι : Fq →+* Ω) (he : 0 < e)
    (hq : Fintype.card Fq = p ^ e) {Gf : Type} [Group Gf] [Finite Gf] (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf)
    (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq)))) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ (r : ℕ) (hr : 0 < r), r0 ≤ r → N ∣ r →
      (pi1geo (BCn Fq r) (LCn Fq r) (p ^ e)).map (ρ.comp (iStar (wC Fq hr) (hwC Fq hr))) =
        (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map ρ := by
  obtain ⟨r0, N, hN0, hc⟩ := chebA2 he Fr ρ hρ
  refine ⟨r0, N, hN0, fun r hr hr0 hNr => ?_⟩
  have := charP_F2 Fq p
  refine jordan_cover _ _ (ρ.comp (iStar (wC Fq hr) (hwC Fq hr))).range
    (map_iStar_geo_le (wC Fq hr) (hwC Fq hr) he ρ)
    (inv_conj_mem_geoB (wC Fq hr) (hwC Fq hr) (p ^ e) ρ)
    (inv_conj_mem_geoA (wC Fq hr) (hwC Fq hr) (p ^ e) ρ) ?_
  intro t ht
  obtain ⟨γ, hγ, hγt⟩ := cover_step Fr hq he ρ hρ hr (hc r hr0 hNr) t ht
  obtain ⟨τ, hτ, h, hh, rfl⟩ := range_decomp Fr ι he hq ρ hρ hr hγ
  exact ⟨τ, hτ, h, hh, hγt⟩

/-- **Lemma 6, case 1**, with the auxiliary field of points chosen as `𝔽̄_q`. -/
theorem spaceFill_geo_eq_closure (p : ℕ) [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
    (he : 0 < e) (hq : Fintype.card Fq = p ^ e) {Gf : Type} [Group Gf] [Finite Gf]
    (ρ : Pi1 Fq[X][X] (F2 Fq) →* Gf) (hρ : IsOpen (ρ.ker : Set (Pi1 Fq[X][X] (F2 Fq)))) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ (r : ℕ) (hr : 0 < r), r0 ≤ r → N ∣ r →
      (pi1geo (BCn Fq r) (LCn Fq r) (p ^ e)).map (ρ.comp (iStar (wC Fq hr) (hwC Fq hr))) =
        (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map ρ :=
  have : CharP (AlgebraicClosure Fq) p :=
    charP_of_injective_algebraMap (algebraMap Fq (AlgebraicClosure Fq)).injective p
  spaceFill_geo_eq (FrobFam.ofCharP (AlgebraicClosure Fq) p) (algebraMap Fq (AlgebraicClosure Fq)) he hq ρ hρ

end RamanujanPetersson.SpaceFillA

end


end

-- ===== S4.Def_RP_SpaceFill_B_Cor7 =====
section

/-!
# S4-SpaceFill-B, file Cor7: **Katz, Space filling curves, Lemma 6 case 2 and Cor. 7**

For a lisse `O`-sheaf `F` on `A²` over `𝔽_q` (a `RepTower T (Pi1 𝔽_q[x][y] (F2 𝔽_q)) d`, `PinkTower T l`) and
`F|C_r = resCn F hr`, its pullback along `i : C_r → A²`, `C_r : y^(q^r) - y = x (x^(q^r) - x)`:
there are `r0` and `N > 0` such that for every `r ≥ r0` with `N ∣ r`
* `spaceFill_geo_eq_tower`: `F|C_r` and `F` have the same geometric monodromy group in `GL_d(O)`;
* `Ggeom_resCn`: the same Zariski closures `Ggeom` in `GL_d(E)`, for every field `E` over `O`;
* `katz_cor7`: if moreover `F(π₁(A²)) ⊆ Ggeom(F)` then `F|C_r(π₁(C_r)) ⊆ Ggeom(F|C_r)`.
"`r` large and divisible" is Gabber's correction to the statement of 1999.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped MatrixGroups

noncomputable section

namespace RamanujanPetersson.SpaceFillB

open RamanujanPetersson Lefschetz SpaceFillA GalCover CurveCoh EtArithB1 EtArithB3 FibBoundB AlgGrpA Polynomial

section Geo

end Geo

section Cn

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] {e : ℕ}
  {O : Type} [CommRing O] {T : CoeffTower O} {l d : ℕ}

/-- **Katz, Lemma 6, case 2**: for `r` large and divisible, `F|C_r` and `F` have the same image of `π₁^geo` in
`GL_d(O)`. -/
theorem spaceFill_geo_eq_tower (hT : PinkTower T l) (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
    (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ (r : ℕ) (hr : 0 < r), r0 ≤ r → N ∣ r →
      (pi1geo (BCn Fq r) (LCn Fq r) (p ^ e)).map (towerGL (resCn F hr)) =
        (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map (towerGL F) := by
  obtain ⟨n0, hn0⟩ := exists_level_towerGL hT F (pi1geo Fq[X][X] (F2 Fq) (p ^ e))
  have := hT.fin n0
  obtain ⟨r0, N, hN, h⟩ := spaceFill_geo_eq_closure p he hq (levelGL F n0) (isOpen_ker_levelGL F n0)
  refine ⟨r0, N, hN, fun r hr hr0 hNr => ?_⟩
  have := charP_F2 Fq p
  rw [towerGL_resCn]
  exact hn0 _ (continuous_iStar (wC Fq hr) (hwC Fq hr)) _
    (isCompact_iff_compactSpace.2 (inferInstance : CompactSpace (pi1geo (BCn Fq r) (LCn Fq r) (p ^ e))))
    (fun b hb => iStar_mem_pi1geo (wC Fq hr) (hwC Fq hr) he hb) (h r hr hr0 hNr)

/-- **Katz, Space filling curves, Cor. 7** (with Gabber's "large and divisible"), over `O_λ`: for a lisse `O`-sheaf
`F` on `A²_{𝔽_q}` there are `r0` and `N > 0` such that for `r ≥ r0` with `N ∣ r` the restriction `F|C_r` to the
space-filling curve `C_r` (smooth, geometrically integral, containing `A²(𝔽_(q^r))`: `smooth_BCn`, `isDomain_bc`,
`map_FCn_of_fix`) has the same geometric monodromy group as `F`, and if the arithmetic monodromy of `F` lies in
`Ggeom(F)`, that of `F|C_r` lies in `Ggeom(F|C_r)`. -/
theorem katz_cor7 (hT : PinkTower T l) (he : 0 < e) (hq : Fintype.card Fq = p ^ e)
    (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d) :
    ∃ r0 N : ℕ, 0 < N ∧ ∀ (r : ℕ) (hr : 0 < r), r0 ≤ r → N ∣ r →
      (pi1geo (BCn Fq r) (LCn Fq r) (p ^ e)).map (towerGL (resCn F hr)) =
          (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map (towerGL F) ∧
        ∀ (E : Type) [Field E] [Algebra O E], Ggeom E (resCn F hr) (p ^ e) = Ggeom E F (p ^ e) ∧
          ((∀ g, glE d O E (towerGL F g) ∈ Ggeom E F (p ^ e)) →
            ∀ g, glE d O E (towerGL (resCn F hr) g) ∈ Ggeom E (resCn F hr) (p ^ e)) := by
  obtain ⟨r0, N, hN, h⟩ := spaceFill_geo_eq_tower hT he hq F
  refine ⟨r0, N, hN, fun r hr hr0 hNr => ⟨h r hr hr0 hNr, fun E _ _ => ?_⟩⟩
  have hE := Ggeom_eq_of_map_eq E F (h r hr hr0 hNr)
  refine ⟨hE, fun ha g => ?_⟩
  rw [hE, towerGL_resCn]
  exact ha _

end Cn

end RamanujanPetersson.SpaceFillB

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

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] {e : ℕ}

/-- **Purity on `C_r`** from `GeomMono` and K8a on `A²`, once the geometric monodromy of `F|C_r` is that of `F`. -/
theorem pure_Cr (hq : Fintype.card Fq = p ^ e) (he : 0 < e) (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) {d : ℕ} (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] (ι : E →+* ℂ)
    (Ω0 : Type) [Field Ω0] [IsAlgClosed Ω0] [Algebra O Ω0] (hΩ0 : Function.Injective (algebraMap O Ω0))
    (hmono : GeomMono (zclosure ((pi1geo Fq[X][X] (F2 Fq) (Fintype.card Fq)).map (glΩ F Ω0))))
    (hK8 : K8aA2 Fq F (ι.comp (algebraMap O E)) p e) (r : ℕ) [hr : Fact (0 < r)]
    (hgeo : (pi1geo (BCn Fq r) (LCn Fq r) (p ^ e)).map (towerGL (resCn F hr.out)) =
      (pi1geo Fq[X][X] (F2 Fq) (p ^ e)).map (towerGL F))
    {d0 : ℕ} (hd0 : 0 < d0) {u0 : Rfin Fq (LCn Fq r) →+* AlgebraicClosure (LCn Fq r)}
    (hu0 : u0 ∈ WeightDrop.ptSet Fq (LCn Fq r) d0) {σ0 : Pi1 (Rfin Fq (LCn Fq r)) (LCn Fq r)}
    (hσ0 : WeightDrop.IsFrobPt Fq (LCn Fq r) d0 u0 σ0) :
    ∀ β ∈ ((F0inf (resC Fq r F) σ0⁻¹).map (ι.comp (algebraMap O E))).charpoly.roots,
      ‖β‖ ^ 2 = (Fintype.card Fq : ℝ) ^ d0 := by
  haveI : CharP (LCn Fq r) p := charP_LCn Fq p r
  classical
  letI : Fintype (BdryS (Rfin Fq (LCn Fq r)) (LCn Fq r) (Fintype.card Fq) (Rinf Fq (LCn Fq r))) :=
    @Fintype.ofFinite _ (finite_bdryS (Fq := Fq) (F := LCn Fq r) hq he)
  obtain ⟨φ, hφ⟩ := exists_isFrobLift_Cr hq he r
  have hmono' : GeomMono (zclosure ((pi1geo (Rfin Fq (LCn Fq r)) (LCn Fq r) (Fintype.card Fq)).map
      (glΩ (resC Fq r F) Ω0))) := by
    rw [hq] at hmono ⊢
    rw [map_glΩ_resC, map_glΩ_eq_of_map_towerGL_eq (resCn F hr.out) F _ _ hgeo]
    exact hmono
  have hK8' : K8aCurve Fq (LCn Fq r) (resC Fq r F) (ι.comp (algebraMap O E)) := by
    intro m hm u hu σ hσ
    have h1 := (wd_isFrobPt_iff Fq (LCn Fq r) hq m u σ).1 hσ
    have h2 := isFrobPt_toBCn Fq r _ u σ h1
    have h3 := isFrobPt_iStar (wC Fq hr.out) (hwC Fq hr.out) _ _ h2
    have h4 := hK8 (AlgebraicClosure (LCn Fq r)) (FrobFam.ofCharP _ p) m hm _
      (fun a => wd_fix Fq (LCn Fq r) hq hu _) _ h3
    rw [F0inf_resC, map_inv, map_inv]
    exact h4
  exact pure_curve Fq (LCn Fq r) hq he l hlq hT (resC Fq r F) hφ E ι Ω0 hΩ0 hmono' hK8' hd0 hu0 hσ0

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

open Places GalCover CurveCoh CP4a Lefschetz SpaceFillA SpaceFillB EtArithB1 EtArithB3 AlgGrpA Rankin

variable {p : ℕ} [Fact p.Prime] {Fq : Type} [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] {e : ℕ}

/-- **`G` is pure of weight 1** (K10): under `GeomMono` for the geometric monodromy on `A²` and pointwise K8a on
`A²`, every eigenvalue `α` of `F(σ⁻¹)` at a Frobenius `σ` of a point of degree `m` (values in any field `Ω` with a
`FrobFam`) has `‖α‖² = q^m`. -/
theorem pure_A2 (hq : Fintype.card Fq = p ^ e) (he : 0 < e) (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    {O : Type} [CommRing O] {T : CoeffTower O} (hT : OTower T l) (hP : PinkTower T l) {d : ℕ}
    (F : RepTower T (Pi1 Fq[X][X] (F2 Fq)) d)
    (E : Type) [Field E] [Algebra O E] [IsFractionRing O E] (ι : E →+* ℂ)
    (Ω0 : Type) [Field Ω0] [IsAlgClosed Ω0] [Algebra O Ω0] (hΩ0 : Function.Injective (algebraMap O Ω0))
    (hmono : GeomMono (zclosure ((pi1geo Fq[X][X] (F2 Fq) (Fintype.card Fq)).map (glΩ F Ω0))))
    (hK8 : K8aA2 Fq F (ι.comp (algebraMap O E)) p e)
    (Ω : Type) [Field Ω] (Fr : FrobFam Ω p) {m : ℕ} (hm : 0 < m) (u : Fq[X][X] →+* Ω)
    (hu : ∀ a, Fr.fr (e * m) (u a) = u a) {σ : Pi1 Fq[X][X] (F2 Fq)}
    (hσ : IsFrobPt Fq[X][X] (F2 Fq) (Fr.fr (e * m)) u σ) :
    ∀ α ∈ ((F0inf F σ⁻¹).map (ι.comp (algebraMap O E))).charpoly.roots,
      ‖α‖ ^ 2 = (Fintype.card Fq : ℝ) ^ m := by
  obtain ⟨r0, N, hN, hkatz⟩ := katz_cor7 hP he hq F
  have hk : 0 < N * (r0 + 1) := Nat.mul_pos hN (Nat.succ_pos _)
  have hr : 0 < m * (N * (r0 + 1)) := Nat.mul_pos hm hk
  haveI : Fact (0 < m * (N * (r0 + 1))) := ⟨hr⟩
  have hr0 : r0 ≤ m * (N * (r0 + 1)) := by
    have h1 : r0 + 1 ≤ N * (r0 + 1) := Nat.le_mul_of_pos_left _ hN
    have h2 : N * (r0 + 1) ≤ m * (N * (r0 + 1)) := Nat.le_mul_of_pos_left _ hm
    omega
  have hNr : N ∣ m * (N * (r0 + 1)) := Dvd.dvd.mul_left (Dvd.intro _ rfl) m
  have hgeo := (hkatz _ hr hr0 hNr).1
  generalize hk' : N * (r0 + 1) = k at hk hr hgeo hr0 hNr
  generalize hr' : m * k = r at hr hgeo
  subst hr'
  haveI : Fact (0 < m * k) := ⟨hr⟩
  haveI : CharP (LCn Fq (m * k)) p := charP_LCn Fq p (m * k)
  have her : e * m * k = e * (m * k) := mul_assoc e m k
  have hσk := isFrobPt_pow' Fr hσ k
  rw [her] at hσk
  have huk : ∀ a, Fr.fr (e * (m * k)) (u a) = u a := fun a => by rw [← her]; exact fr_fix_mul Fr (hu a) k
  obtain ⟨u', hσ', hu', hc'⟩ := exists_pt_change Fq Fr (Nat.mul_pos he hr) u huk hσk
    (AlgebraicClosure (LCn Fq (m * k))) (FrobFam.ofCharP (AlgebraicClosure (LCn Fq (m * k))) p)
  obtain ⟨F', hF'⟩ := exists_frob_on_Cn (FrobFam.ofCharP (AlgebraicClosure (LCn Fq (m * k))) p) hq he hr u' hu'
  have hA := isFrobPt_iStar (wC Fq hr) (hwC Fq hr) _ _ hF'
  rw [liftB_comp] at hA
  have hfin : (Set.range u').Finite :=
    (FrobFam.ofCharP (AlgebraicClosure (LCn Fq (m * k))) p).finite_range_of_fix (Nat.mul_pos he hr) hu'
  have hcp : (F0inf F (σ ^ k)⁻¹).charpoly = (F0inf F (iStar (wC Fq hr) (hwC Fq hr) F')⁻¹).charpoly := by
    refine charpoly_F0inf_eq_of_conj F _ _ fun n => ?_
    have hker : IsOpen ((levelGL F n).rangeRestrict.ker : Set (Pi1 Fq[X][X] (F2 Fq))) := by
      rw [MonoidHom.ker_rangeRestrict]
      exact isOpen_ker_levelGL F n
    obtain ⟨g, hg⟩ := isConj_iff.1 (isConj_of_isFrobPt (levelGL F n).rangeRestrict hker _ u' hfin hσ' hA)
    refine ⟨(g : Matrix.GeneralLinearGroup (Fin d) (T.Λ n)), ?_⟩
    have hg' := congrArg Subtype.val hg
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MonoidHom.coe_rangeRestrict] at hg'
    rw [map_inv, map_inv, ← hg']
    group
  have hu0 := mem_ptSet_Cr hq (m * k) u' hu' hc' (map_FCn_of_fix _ hq hu')
  have hσ0 := (wd_isFrobPt_iff Fq (LCn Fq (m * k)) hq (m * k) _ _).2 (isFrobPt_toRfin Fq (m * k) _ _ F' hF')
  have hcurve := pure_Cr hq he l hlq hT F E ι Ω0 hΩ0 hmono hK8 (m * k) hgeo hr hu0 hσ0
  have hres : F0inf (resC Fq (m * k) F) (cgC Fq (m * k) F')⁻¹ = F0inf F (iStar (wC Fq hr) (hwC Fq hr) F')⁻¹ := by
    rw [← map_inv, F0inf_resC_cgC, map_inv]
  intro α hα
  have hαk := pow_mem_roots_charpoly hα k
  rw [← Matrix.map_pow, ← F0inf_pow, inv_pow, Matrix.charpoly_map, hcp, ← Matrix.charpoly_map, ← hres] at hαk
  have h1 := hcurve _ hαk
  have h2 : (‖α‖ ^ 2) ^ k = ((Fintype.card Fq : ℝ) ^ m) ^ k := by
    rw [← pow_mul, ← pow_mul, mul_comm 2 k, pow_mul, ← norm_pow, h1]
  exact (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 h2

end

end RankinFamily
end RamanujanPetersson


end


