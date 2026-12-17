-- Prove2me | Definitions.hex_72.hex_11.Def_RPLib_FX_RkF_009
-- name    : RPLib_FX_RkF_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:35:27.551229+00:00
-- url     : https://prove2.me/theorems/7211e235-ab80-5d4c-9ca7-a60059d191f3
-- title:
--   Purity of weight 1 by Rankin's method (Katz), library file 009
-- statement:
--   File 009 of the library for purity of weight 1 by Rankin's method (Katz): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_WeightDrop_PtS`: S4-Degeneration, WD-PtS: canonical Lefschetz point sums over `O` (K5, point sums)
--   * `S4.Def_RP_WeightDrop_PtB`: S4-Degeneration, WD-PtB: the point-sum bound for tensor powers (K5, step (iii))
--   * `S4.Def_RP_RankinFamily_Pt`: S4-RankinFamily, file Pt: point sums of `(F ⊗ F^∨)^{⊗2a}` dominate one point (K10)
--   * `S4.Def_RP_RankinFamily_PureC`: S4-RankinFamily, file PureC: purity on a curve from pointwise K8a (K10)
--   * `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
--   * `S4.Def_RP_FibBound_B_Bad1`: S4-FibBound-B, step Bad1: specialising the generic roots, and properness of generic partial products
--   * `S4.Def_RP_FibBound_B_Bad2`: S4-FibBound-B, step Bad2: finitely many bad slopes
--   * `S4.Def_RP_FibBound_B_Fin`: S4-FibBound-B, step Fin: a good slope defined over a finite field
--   * `S4.Def_RP_FibBound_B_O3a`: S4-FibBound-B, second pass, O3' step 1: the residue ring of `ptM` embedded twice into `K_U(B)`
--   * `S4.Def_RP_FibBound_B_O3b`: S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`
--   * `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
--   * `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
--   * `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
--
--   **Formalization note.** One file of a library formalizing the purity step of Katz's proof of Deligne's Weil II by Rankin's method: a lisse $\ell$-adic sheaf $\mathcal F$ on the affine plane over $\mathbb F_q$, given as a compatible tower of continuous representations `RepTower` of `Pi1 Fq[X][X] (FractionRing Fq[X][X])`, whose geometric monodromy is big (`GeomMono`: irreducible, and finite, or containing $SL_d$, or an orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a (`K8aA2`), is pure of weight 1 (`pure_A2`): every eigenvalue $\alpha$ of a geometric Frobenius at a point of degree dividing $m$ has $|\alpha|^2 = q^m$. The proof restricts $\mathcal F$ to Katz's space-filling curves $C_r : y^{q^r} - y = x (x^{q^r} - x)$, uses the Grothendieck-Lefschetz trace formula and the weight bound for $H^2_c$ of the tensor powers $(\mathcal F \otimes \mathcal F^\vee)^{\otimes k}$ on these curves, and Rankin's positive coefficient lemma. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (Rankin's method, pp. 23-26); N. M. Katz, Space filling curves over finite fields, Math. Res. Lett. 6 (1999), 613-624; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck, Revêtements étales et groupe fondamental, SGA 1

import Mathlib
import Definitions.hex_05.hex_b3.Def_RPLib_FX_RkF_001
import Definitions.hex_8f.hex_df.Def_RPLib_FX_RkF_002
import Definitions.hex_78.hex_59.Def_RPLib_FX_RkF_003
import Definitions.hex_14.hex_ed.Def_RPLib_FX_RkF_004
import Definitions.hex_c8.hex_e1.Def_RPLib_FX_RkF_007

/-!
# Purity of weight 1 by Rankin's method (Katz), library file 009

Declarations of the formalization of the purity step of Katz's proof of Weil II by Rankin's method: a lisse
l-adic sheaf on the affine plane over Fq whose geometric monodromy is big (finite, or containing SL, or an
orthogonal or symplectic group) and which satisfies the pointwise duality hypothesis K8a is pure of weight 1
(pure_A2): l-adic towers and their Frobenius matrices, the trace formula on curves, H^2_c of tensor powers,
Rankin's positive coefficient lemma, Pink's lemma, and Katz's space-filling curves C_r, re-hosted declaration
by declaration from the library modules below, on top of the published libraries RPLib_FX_Lisse2D_*,
RPLib_FX_EtPBC*_*, RPLib_FX_FourC_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_WeightDrop_PtS`: S4-Degeneration, WD-PtS: canonical Lefschetz point sums over `O` (K5, point sums)
* `S4.Def_RP_WeightDrop_PtB`: S4-Degeneration, WD-PtB: the point-sum bound for tensor powers (K5, step (iii))
* `S4.Def_RP_RankinFamily_Pt`: S4-RankinFamily, file Pt: point sums of `(F ⊗ F^∨)^{⊗2a}` dominate one point (K10)
* `S4.Def_RP_RankinFamily_PureC`: S4-RankinFamily, file PureC: purity on a curve from pointwise K8a (K10)
* `S4.Def_RP_FibBound_B_Hen`: S4-FibBound-B, step Hen: generic roots by Hensel's lemma in `K[s]⟦b⟧`
* `S4.Def_RP_FibBound_B_Bad1`: S4-FibBound-B, step Bad1: specialising the generic roots, and properness of generic partial products
* `S4.Def_RP_FibBound_B_Bad2`: S4-FibBound-B, step Bad2: finitely many bad slopes
* `S4.Def_RP_FibBound_B_Fin`: S4-FibBound-B, step Fin: a good slope defined over a finite field
* `S4.Def_RP_FibBound_B_O3a`: S4-FibBound-B, second pass, O3' step 1: the residue ring of `ptM` embedded twice into `K_U(B)`
* `S4.Def_RP_FibBound_B_O3b`: S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`
* `S4.Def_RP_FibBound_B_O5a`: S4-FibBound-B, second pass, O5 step 1: the origin and its residue field upstairs
* `S4.Def_RP_FibBound_B_O5b`: S4-FibBound-B, second pass, O5 step 2: a primitive element separating the points over the origin
* `S4.Def_RP_FibBound_B_O5c1`: S4-FibBound-B, O5 step 3a: the minimal polynomial of `θ` over `A2 K`
-/

set_option autoImplicit false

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

/-- **The canonical point sum** `Σ_{u ∈ U(𝔽_{q^m})} Tr(F_u⁻¹)` over `O`. -/
def ptN {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d) (m : ℕ) : O :=
  ∑ᶠ u ∈ ptSet Fq K m, Matrix.trace (F0inf F (frU Fq K m u)⁻¹)

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **`ptN` reduces to point sums** at every level, for every auxiliary degree `R`. -/
theorem isPtSumO_ptN {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ} (hm : 0 < m)
    (n R : ℕ) (hR : 0 < R) : ∃ rr, R ∣ rr ∧ IsPtSumO Fq K hq F m n rr (T.π (n + 1) (ptN Fq K F m)) := by
  classical
  have hQ : 1 < p ^ (e * R) := Nat.one_lt_pow (Nat.mul_pos he hR).ne' (Fact.out : p.Prime).one_lt
  obtain ⟨S, Fu, hS, hFu⟩ := exists_ptData Fq K hq hQ hφ hm (iterateFrobenius (AlgebraicClosure K) p (e * m))
    (frK_apply Fq K hq m) (ιKS Fq K hq R)
  refine ⟨R, dvd_rfl, hQ, AlgebraicClosure K, inferInstance, inferInstance, _, frK_apply Fq K hq m,
    ιKS Fq K hq R, S, Fu, hS, hFu, ?_⟩
  have hSet : (S : Set (Rfin Fq K →+* AlgebraicClosure K)) = ptSet Fq K m := by
    ext u
    rw [Finset.mem_coe, hS, ιKS_comp]
    refine and_congr_right fun _ => ⟨fun h a => ?_, fun h => RingHom.ext fun a => ?_⟩
    · have h1 := RingHom.congr_fun h a
      rwa [RingHom.comp_apply, frK_apply Fq K hq] at h1
    · rw [RingHom.comp_apply, frK_apply Fq K hq, h a]
  rw [ptN, ← hSet, finsum_mem_coe_finset, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h1 := trace_F0 (F := F) (frU Fq K m u)⁻¹ n 1
  rw [pow_one, pow_one] at h1
  rw [h1]
  obtain ⟨w, hw1, hw2, -⟩ := hFu u hu
  have hfr : IsFrobPt Fq K m u (Fu u) := ⟨w, hw1, fun b => by rw [hw2, frK_apply Fq K hq]⟩
  obtain ⟨τ, hτ⟩ := (isFrobPt_frU Fq K hfr).exists_conj Fq K hfr
  rw [hτ, trace_conj_inv]

end PtS

end

end WeightDrop
end RamanujanPetersson


end

-- ===== S4.Def_RP_WeightDrop_PtB =====
section

/-!
# S4-Degeneration, WD-PtB: the point-sum bound for tensor powers (K5, step (iii))

`ptN (tensTower F k) m = Σ_u Tr(F_u⁻¹)^k` (**`ptN_tens`**), and if every Frobenius at a point of `U(𝔽_{q^m})` has
`ι`-eigenvalues of absolute value `≤ B^m` (pointwise purity), then
`‖ι ptN (tensTower F k) m‖ ≤ #U(𝔽_{q^m}) · (d B^m)^k` (**`norm_ptN_tens_le`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace WeightDrop

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Residue Lefschetz

section PtB

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

theorem ptN_tens {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    (k m : ℕ) :
    ptN Fq K (tensTower F k) m = ∑ᶠ u ∈ ptSet Fq K m, Matrix.trace (F0inf F (frU Fq K m u)⁻¹) ^ k := by
  simp only [ptN, F0inf_tensTower, trace_kp]

end PtB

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

open Places GalCover CurveCoh Lefschetz WeightDrop SpaceFillB

section Conj

end Conj

section Pt

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

/-- **Positive traces of `F ⊗ F^∨`** at every Frobenius of every point (K8b). -/
def PosTr {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    (ι' : O →+* ℂ) : Prop :=
  ∀ m, 0 < m → ∀ u ∈ ptSet Fq K m, ∀ σ, IsFrobPt Fq K m u σ →
    ∃ r : ℝ, 0 ≤ r ∧ ι' (F0inf F σ⁻¹).trace * ι' (F0inf F σ).trace = (r : ℂ)

theorem ptN_adPow {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    (k m : ℕ) :
    ptN Fq K (tensTower (adTower F) k) m =
      ∑ᶠ u ∈ ptSet Fq K m, ((F0inf F (frU Fq K m u)⁻¹).trace * (F0inf F (frU Fq K m u)).trace) ^ k := by
  rw [ptN_tens]
  simp only [F0inf_adTower, trace_adM, inv_inv]

variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
/-- The point sum of `(F ⊗ F^∨)^{⊗2a}` as a finite sum of nonnegative reals `r_u^(2a)`. -/
theorem exists_ptN_adPow_eq {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) (ι' : O →+* ℂ) (hpos : PosTr Fq K F ι') {φ : Pi1 (Rfin Fq K) K}
    (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∃ (s : Finset (Rfin Fq K →+* AlgebraicClosure K)) (t : (Rfin Fq K →+* AlgebraicClosure K) → ℝ),
      (∀ u, u ∈ s ↔ u ∈ ptSet Fq K m) ∧ (∀ u ∈ s, 0 ≤ t u) ∧
      (∀ u ∈ s, ∀ σ, IsFrobPt Fq K m u σ → ι' (F0inf F σ⁻¹).trace * ι' (F0inf F σ).trace = (t u : ℂ)) ∧
      ι' (ptN Fq K (tensTower (adTower F) k) m) = ∑ u ∈ s, ((t u : ℂ)) ^ k := by
  classical
  have hfin := ptSet_finite Fq K hq hm
  have hex : ∀ u ∈ ptSet Fq K m, ∃ r : ℝ, 0 ≤ r ∧ ∀ σ, IsFrobPt Fq K m u σ →
      ι' (F0inf F σ⁻¹).trace * ι' (F0inf F σ).trace = (r : ℂ) := by
    intro u hu
    obtain ⟨σ0, hσ0⟩ := exists_isFrobPt Fq K hq he hφ hm hu
    obtain ⟨r, hr, hσr⟩ := hpos m hm u hu σ0 hσ0
    refine ⟨r, hr, fun σ hσ => ?_⟩
    obtain ⟨τ, rfl⟩ := hσ0.exists_conj Fq K hσ
    rw [show (τ * σ0 * τ⁻¹)⁻¹ = τ * σ0⁻¹ * τ⁻¹ by group, trace_F0inf_conj, trace_F0inf_conj, hσr]
  choose! t ht0 ht using hex
  refine ⟨hfin.toFinset, t, fun u => Set.Finite.mem_toFinset hfin, fun u hu => ht0 u ((hfin.mem_toFinset).1 hu),
    fun u hu σ hσ => ht u ((hfin.mem_toFinset).1 hu) σ hσ, ?_⟩
  rw [ptN_adPow, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := (hfin.mem_toFinset).1 hu
  obtain ⟨σ0, hσ0⟩ := exists_isFrobPt Fq K hq he hφ hm hu'
  rw [map_pow, map_mul, ← ht u hu' _ (isFrobPt_frU Fq K hσ0)]

include hq he in
/-- The point sums of `(F ⊗ F^∨)^{⊗2a}` are `≥ 0`. -/
theorem ptN_adPow_nonneg {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) (ι' : O →+* ℂ) (hpos : PosTr Fq K F ι') {φ : Pi1 (Rfin Fq K) K}
    (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ} (hm : 0 < m) (a : ℕ) :
    0 ≤ ι' (ptN Fq K (tensTower (adTower F) (2 * a)) m) := by
  obtain ⟨s, t, -, -, -, h⟩ := exists_ptN_adPow_eq Fq K hq he F ι' hpos hφ hm (2 * a)
  rw [h]
  exact Finset.sum_nonneg fun u _ => ofReal_pow_two_mul_nonneg a

include hq he in
/-- **Domination by one point**: for a Frobenius `σ0` at `u0 ∈ U(𝔽_{q^d0})` and `d0 ∣ m`, the point sum of
`(F ⊗ F^∨)^{⊗2a}` in degree `m` is `≥ (ι' tr F(σ0^(-m/d0)) · ι' tr F(σ0^(m/d0)))^(2a)`. -/
theorem le_ptN_adPow {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) (ι' : O →+* ℂ) (hpos : PosTr Fq K F ι') {φ : Pi1 (Rfin Fq K) K}
    (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {d0 : ℕ} {u0 : Rfin Fq K →+* AlgebraicClosure K}
    (hu0 : u0 ∈ ptSet Fq K d0) {σ0 : Pi1 (Rfin Fq K) K} (hσ0 : IsFrobPt Fq K d0 u0 σ0) {j : ℕ} (hm : 0 < d0 * j)
    (a : ℕ) :
    (ι' (F0inf F (σ0 ^ j)⁻¹).trace * ι' (F0inf F (σ0 ^ j)).trace) ^ (2 * a) ≤
      ι' (ptN Fq K (tensTower (adTower F) (2 * a)) (d0 * j)) := by
  classical
  obtain ⟨s, t, hs, -, ht, h⟩ := exists_ptN_adPow_eq Fq K hq he F ι' hpos hφ hm (2 * a)
  have hu0s : u0 ∈ s := (hs u0).2 (mem_ptSet_mul Fq K hu0 j)
  rw [h, ht u0 hu0s _ (isFrobPt_pow Fq K hσ0 j)]
  exact Finset.single_le_sum (f := fun u => ((t u : ℂ)) ^ (2 * a)) (fun u _ => ofReal_pow_two_mul_nonneg a) hu0s

end Pt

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

/-- **Pointwise K8a on the curve**: at every Frobenius `σ` of every point of degree `m ≥ 1`, `F(σ⁻¹)` (in `ℂ`
through `ι'`) is K8a-dual with `Q = q^m`. -/
def K8aCurve {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ} (F : RepTower T (Pi1 (Rfin Fq K) K) d)
    (ι' : O →+* ℂ) : Prop :=
  ∀ m, 0 < m → ∀ u ∈ WeightDrop.ptSet Fq K m, ∀ σ, WeightDrop.IsFrobPt Fq K m u σ →
    K8aMat ((F0inf F σ⁻¹).map ι') ((Fintype.card Fq : ℝ) ^ m)

/-- K8a at all points gives `PosTr`. -/
theorem posTr_of_k8a {O : Type} [CommRing O] {T : CoeffTower O} {d : ℕ}
    (F : RepTower T (Pi1 (Rfin Fq K) K) d) (ι' : O →+* ℂ) (h : K8aCurve Fq K F ι') : PosTr Fq K F ι' := by
  intro m hm u hu σ hσ
  have hQ : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ m := pow_pos (Nat.cast_pos.2 Fintype.card_pos) m
  obtain ⟨r, hr, hrr⟩ := trace_mul_trace_inv_nonneg hQ (h m hm u hu σ hσ)
  refine ⟨r, hr, ?_⟩
  rw [map_F0inf_inv_inv, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace] at hrr
  exact hrr

end

end RankinFamily
end RamanujanPetersson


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

-- ===== S4.Def_RP_FibBound_B_O3a =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O3' step 1: the residue ring of `ptM` embedded twice into `K_U(B)`

Setting of Pi (REPLY_022): `w : proChart A K A → proChart B L B` is a pull point, and `M ≤ maxUnram A K` is finite
Galois. Write `Ω := maxUnram B L`, `S_M := integralClosure A M`, `DM := S_M ⧸ ptM`.
* `phiM : S_M → Ω`, `y ↦ w (jPt y)`. Its kernel is `ptM` (`mem_ptM_iff`). On `A` it is `A → B → Ω`
  (`phiM_algebraMap`).
* `psi1 : DM → Ω` (induced by `phiM`). For `g` with `g • ptM = ptM`, `psi2 g : DM → Ω` is induced by
  `phiM ∘ g`. Both are injective.
* `exists_poly_psi1`: when `A → B` is onto, every `x ∈ Ω` is a root of a nonzero polynomial over `DM` (via `psi1`).
  (`x` is algebraic over `L = Frac B`, hence over `B`; lift the coefficients to `A`, then map to `DM`.)
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3
open scoped Pointwise

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (M : IntermediateField K (AlgebraicClosure K)) (hMU : M ≤ maxUnram A K)
-- variable block copied from Def_RP_FibBound_B_Pi.lean

  -- from Def_RP_CurveCoh_Curve.lean (`proChart`), Def_RP_Lefschetz_PtPro.lean (`jPt`),
  -- Def_RP_GalCover.lean (`maxUnram`)

  -- CHECK: the `algebraMap` of the subalgebra `integralClosure B Ω` into `Ω` is `Subtype.val` by `rfl`.
  -- Fallback: `fun x y h => Subtype.ext h`.

  -- `ptM` from Def_RP_FibBound_B_Pi.lean

  -- CHECK: `IsScalarTower B (integralClosure B Ω) Ω` is Mathlib's subalgebra instance; fallback `rfl`.

  -- from Mathlib RingTheory.Ideal.Quotient.Operations (`lift_injective_of_ker_le_ideal (I) {f} (H) (hI : ker f ≤ I)`)

      -- from Mathlib Algebra.Ring.Action.Basic (`MulSemiringAction.toRingHom`, simps `toRingHom_apply`),
      -- Mathlib RingTheory.Ideal.Pointwise (`Ideal.smul_mem_pointwise_smul (m) (r) (S) : r ∈ S → m • r ∈ m • S`)

theorem psi2_mk (g : M ≃ₐ[K] M) (hg : g • ptM w M hMU = ptM w M hMU) (y : integralClosure A M) :
    psi2 w M hMU g hg (Ideal.Quotient.mk (ptM w M hMU) y) = phiM w M hMU (g • y) :=
  Ideal.Quotient.lift_mk _ _ _

theorem psi2_injective (g : M ≃ₐ[K] M) (hg : g • ptM w M hMU = ptM w M hMU) :
    Function.Injective (psi2 w M hMU g hg) :=
  RingHom.lift_injective_of_ker_le_ideal _ _ fun a ha => by
    have h1 : phiM w M hMU (g • a) = 0 := RingHom.mem_ker.1 ha
    rw [← mem_ptM_iff, ← hg] at h1
    exact Ideal.smul_mem_pointwise_smul_iff.1 h1
    -- from Mathlib RingTheory.Ideal.Pointwise (`Ideal.smul_mem_pointwise_smul_iff : a • x ∈ a • S ↔ x ∈ S`)

end RamanujanPetersson.FibBoundB

end

end

-- ===== S4.Def_RP_FibBound_B_O3b =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# S4-FibBound-B, second pass, O3' step 2: extending `ḡ` to an element of `π₁(B)`

`DM = S_M ⧸ ptM` sits in `Ω = maxUnram B L` in two ways: `psi1` and `psi2 g`. Make `Ω` a `DM`-algebra by `psi1`
and `K̄_L := AlgebraicClosure L` a `DM`-algebra by `psi2 g`. `Ω` is algebraic over `DM` (`exists_poly_psi1`). So
`IsAlgClosed.lift` gives a `DM`-algebra map `λ : Ω → K̄_L` with `λ ∘ psi1 = psi2 g`. It fixes `B`, hence `L`, so
it is an `L`-embedding. Restricting to the normal `Ω/L` (`AlgHom.restrictNormal'`) gives `σ ∈ π₁(B)` with
`σ (w (jPt y)) = w (jPt (g • y))`.

* `algHomOfAgree` (generic): an `R`-algebra map that agrees with `algebraMap` on `L` is an `L`-algebra map.
* **`exists_sigma`**: O3' with the extra hypothesis `A → B` onto.
* `O3sStmt` (O3' with `Function.Surjective (algebraMap A B)`), **`o3s_holds : O3sStmt`**.
* **`surjective_of_stab_s`**: if every `g ∈ Gal(M/K)` fixes `ptM`, then `res_M ∘ i_* : π₁(B) → Gal(M/K)` is onto
  (`h = res (i_* σ)` agrees with `g` modulo `ptM`, so `g⁻¹ h` is inertia, trivial by unramifiedness).

The hypothesis `A → B` onto is used only in `exists_poly_psi1` (algebraicity of `Ω` over the image of `DM`); in the
one use (the line `X₀ = s0·X₁`) it is `slopeHom_surjective` (DVR).
-/

open Polynomial

noncomputable section

namespace RamanujanPetersson.FibBoundB

open RamanujanPetersson GalCover CurveCoh Lefschetz EtArithB3
open scoped Pointwise

section Generic

end Generic

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (M : IntermediateField K (AlgebraicClosure K)) (hMU : M ≤ maxUnram A K)
-- variable block copied from Def_RP_FibBound_B_Pi.lean

include hw in
set_option synthInstance.maxHeartbeats 100000 in
/-- **O3' (surjective form).** -/
theorem exists_sigma (hsurj : Function.Surjective (algebraMap A B)) [FiniteDimensional K M] [IsGalois K M]
    (g : M ≃ₐ[K] M) (hg : g • ptM w M hMU = ptM w M hMU) :
    ∃ σ : Pi1 B L, ∀ y, σ • w (jPt A K hMU y) = w (jPt A K hMU (g • y)) := by
  have := ptM_isPrime w M hMU -- from Def_RP_FibBound_B_Pi.lean
  let : Algebra (DM w M hMU) (maxUnram B L) := (psi1 w M hMU).toAlgebra
  let : Algebra (DM w M hMU) (AlgebraicClosure L) :=
    ((algebraMap (maxUnram B L) (AlgebraicClosure L)).comp (psi2 w M hMU g hg)).toAlgebra
  have e1 : algebraMap (DM w M hMU) (maxUnram B L) = psi1 w M hMU := rfl
  have e2 : algebraMap (DM w M hMU) (AlgebraicClosure L) =
      (algebraMap (maxUnram B L) (AlgebraicClosure L)).comp (psi2 w M hMU g hg) := rfl
  have : Module.IsTorsionFree (DM w M hMU) (maxUnram B L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (by rw [e1]; exact psi1_injective w M hMU)
  have : Module.IsTorsionFree (DM w M hMU) (AlgebraicClosure L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (by
      rw [e2]
      exact (algebraMap (maxUnram B L) (AlgebraicClosure L)).injective.comp (psi2_injective w M hMU g hg))
  -- from Mathlib Algebra.Algebra.Basic (`Module.isTorsionFree_iff_algebraMap_injective`, domains)
  have : Algebra.IsAlgebraic (DM w M hMU) (maxUnram B L) := ⟨fun x => by
    obtain ⟨p, hp0, hpx⟩ := exists_poly_psi1 w hw M hMU hsurj x
    exact ⟨p, hp0, by rw [Polynomial.aeval_def, e1]; exact hpx⟩⟩
  obtain ⟨lam, -⟩ : ∃ _ : maxUnram B L →ₐ[DM w M hMU] AlgebraicClosure L, True := ⟨IsAlgClosed.lift, trivial⟩
  -- from Mathlib FieldTheory.IsAlgClosed.Basic (`IsAlgClosed.lift : S →ₐ[R] M`, `[IsDomain R] [IsDomain S]
  -- [IsTorsionFree R S] [IsTorsionFree R M] [Algebra.IsAlgebraic R S] [IsAlgClosed M]`)
  have hlam : ∀ z : DM w M hMU, lam (psi1 w M hMU z) =
      algebraMap (maxUnram B L) (AlgebraicClosure L) (psi2 w M hMU g hg z) := fun z => by
    rw [← e1, AlgHom.commutes, e2, RingHom.comp_apply]
  have hB : ∀ b : B, lam (algebraMap B (maxUnram B L) b) = algebraMap B (AlgebraicClosure L) b := fun b => by
    obtain ⟨a, rfl⟩ := hsurj b
    rw [← phiM_algebraMap w hw M hMU a, ← psi1_mk w M hMU, hlam, psi2_mk, smul_algebraMap,
      phiM_algebraMap w hw M hMU a]
    -- from Mathlib Algebra.Algebra.Defs (`smul_algebraMap (a) (r) [SMulCommClass α R A]`); the class
    -- `SMulCommClass (M ≃ₐ[K] M) A M` is `algEquiv_smulCommClass` (Def_RP_GalCover.lean)
    rfl
  have hL : lam.toRingHom.comp (algebraMap L (maxUnram B L)) = algebraMap L (AlgebraicClosure L) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors B) (RingHom.ext fun b => ?_)
    -- from Mathlib RingTheory.Localization.Defs (`IsLocalization.ringHom_ext (M) ⦃j k⦄ (h)`)
    simp only [RingHom.comp_apply]
    change lam (algebraMap L (maxUnram B L) (algebraMap B L b)) = algebraMap L (AlgebraicClosure L) (algebraMap B L b)
    rw [← IsScalarTower.algebraMap_apply B L (maxUnram B L), hB, IsScalarTower.algebraMap_apply B L (AlgebraicClosure L)]
  have hL' : ∀ x : L, lam (algebraMap L (maxUnram B L) x) = algebraMap L (AlgebraicClosure L) x :=
    fun x => RingHom.congr_fun hL x
  have hσ : ∀ z : maxUnram B L, algebraMap (maxUnram B L) (AlgebraicClosure L)
      ((algHomOfAgree lam hL').restrictNormal' (maxUnram B L) z) = lam z := fun z => by
    show algebraMap (maxUnram B L) (AlgebraicClosure L)
      ((algHomOfAgree lam hL').restrictNormal (maxUnram B L) z) = lam z
    rw [AlgHom.restrictNormal_commutes]
    exact algHomOfAgree_apply lam hL' z
    -- from Mathlib FieldTheory.Normal.Defs (`AlgHom.restrictNormal'` is `AlgEquiv.ofBijective (restrictNormal ϕ E) _`,
    -- `AlgHom.restrictNormal_commutes`); `Normal L (maxUnram B L)` from `maxUnram_isGalois` (Def_RP_GalCover.lean)
  refine ⟨(algHomOfAgree lam hL').restrictNormal' (maxUnram B L), fun y => ?_⟩
  apply Subtype.ext
  show (algHomOfAgree lam hL').restrictNormal' (maxUnram B L) (phiM w M hMU y) = phiM w M hMU (g • y)
  -- CHECK: the `Pi1 B L`-action on `proChart B L B = integralClosure B Ω` is `σ • z = ⟨σ z, _⟩`
  -- (`integralClosure.coe_smul`, `AlgEquiv.smul_def`, both `rfl`), and `phiM y` is `↑(w (jPt y))` by `rfl`.
  -- Fallback: `rw [integralClosure.coe_smul, AlgEquiv.smul_def]` before `show`.
  apply (algebraMap (maxUnram B L) (AlgebraicClosure L)).injective
  rw [hσ, ← psi1_mk w M hMU y, hlam, psi2_mk]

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

theorem ιM_injective [h : 𝔐.IsMaximal] : Function.Injective (ιM K M 𝔐) := by
  have : Nontrivial (integralClosure (A2 K) M ⧸ 𝔐) := Ideal.Quotient.nontrivial_iff.2 h.ne_top
  exact (ιM K M 𝔐).injective

  -- from Mathlib RingTheory.Ideal.Quotient.Defs (`Ideal.Quotient.eq : mk I x = mk I y ↔ x - y ∈ I`)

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

variable {M} {𝔐 : Ideal (integralClosure (A2 K) M)} [𝔐.IsMaximal]

theorem smul_isMaximal (h𝔐 : 𝔐.comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K)
    (h : M ≃ₐ[FK2 K] M) : (h • 𝔐).IsMaximal := by
  have hc : (h • 𝔐).comap (algebraMap (A2 K) (integralClosure (A2 K) M)) = m0 K :=
    (Ideal.under_smul (A2 K) 𝔐 h).trans h𝔐
    -- from Mathlib RingTheory.Ideal.Over (`Ideal.under_smul (A) (P) (g) [SMulCommClass G A B]`)
  have := m0_isMaximal K
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A2 K) (h • 𝔐) (by rw [hc]; infer_instance)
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

  -- from Mathlib Algebra.Polynomial.AlgebraMap (`aeval_algHom_apply : aeval (f x) p = f (aeval x p)`)

  -- from Mathlib FieldTheory.Galois.Basic (`IsGalois.fixedField_fixingSubgroup (K)`, `IntermediateField.fixedField_bot`)

theorem natDegree_minpoly_theta (θ : integralClosure (A2 K) M)
    (hfix : ∀ g : M ≃ₐ[FK2 K] M, g • θ = θ → g = 1) :
    (minpoly (A2 K) (θ : M)).natDegree = Module.finrank (FK2 K) M := by
  have hint : IsIntegral (A2 K) (θ : M) := θ.2
  have hintF : IsIntegral (FK2 K) (θ : M) := Algebra.IsIntegral.isIntegral _
  rw [← (minpoly.monic hint).natDegree_map (algebraMap (A2 K) (FK2 K)),
    ← minpoly.isIntegrallyClosed_eq_field_fractions' (FK2 K) hint, ← IntermediateField.adjoin.finrank hintF,
    adjoin_theta_eq_top K θ hfix, IntermediateField.finrank_top']
  -- from Mathlib FieldTheory.Minpoly.IsIntegrallyClosed (`minpoly.isIntegrallyClosed_eq_field_fractions' (K) (hs)`),
  -- Mathlib FieldTheory.IntermediateField.Adjoin.Basic (`adjoin.finrank (hx)`, `finrank_top'`)
  -- CHECK: `IsIntegrallyClosed (A2 K)` from Mathlib's UFD instance (`MvPolynomial` over a field is a UFD;
  -- `UniqueFactorizationMonoid.instIsIntegrallyClosed`, RingTheory.Polynomial.RationalRoot)

  -- from Def_RP_FibBound_B_NoPMF.lean (`NoPMF`, `noPMF_of_irreducible`)

end Theta

end RamanujanPetersson.FibBoundB

end

end


