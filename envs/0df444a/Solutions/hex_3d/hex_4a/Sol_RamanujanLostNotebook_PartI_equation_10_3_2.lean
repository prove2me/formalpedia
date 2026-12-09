-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_3_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:49:35.482998+00:00
-- url     : https://prove2.me/submissions/22398258-e44b-49f7-ad2b-ac7851f819e1

import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_9f.hex_bf.Def_RNotes_P2M_PartI_equation_10_3_2_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_3_2`

Title: Logarithmic asymptotic of the reciprocal product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.3, p. 247, eq. (10.3.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Topology
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

private lemma p1032_factor_pos (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (j : ℕ) :
    0 < 1 - a * b ^ j := by
  have hle : a * b ^ j ≤ a * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ hb.le hb1.le) ha.le
  linarith

private lemma p1032_hasProd_log (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) ∧
    HasProd (fun j : ℕ => (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j)
      ((Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j)) : ℝ) : ℂ) := by
  have hgeom : Summable (fun j : ℕ => a * b ^ j) :=
    (summable_geometric_of_lt_one hb.le hb1).mul_left a
  have hlog : Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) := by
    simpa only [sub_eq_add_neg] using
      Real.summable_log_one_add_of_summable hgeom.neg
  have hr : HasProd (fun j : ℕ => 1 - a * b ^ j)
      (Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j))) :=
    Real.hasProd_of_hasSum_log (p1032_factor_pos a b ha ha1 hb hb1) hlog.hasSum
  refine ⟨hlog, ?_⟩
  refine (hr.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun ?_
  intro j
  change (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j =
    ((1 - a * b ^ j : ℝ) : ℂ)
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]

private lemma p1032_poch_real (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    (qPochInf (a : ℂ) (b : ℂ)).re =
      Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j)) := by
  unfold qPochInf
  rw [(p1032_hasProd_log a b ha ha1 hb hb1).2.tprod_eq, Complex.ofReal_re]

private lemma p1032_poch_ofReal (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    qPochInf (a : ℂ) (b : ℂ) =
      ((Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j)) : ℝ) : ℂ) := by
  unfold qPochInf
  exact (p1032_hasProd_log a b ha ha1 hb hb1).2.tprod_eq

/-- The logarithm of a real q-Pochhammer product, expanded as a Lambert
series. This is the product/logarithm and double-series interchange part of
the proof of equation (10.3.2). -/
private lemma p1032_log_poch_lambert (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Summable (fun m : ℕ => a ^ (m + 1) / ((m : ℝ) + 1) /
      (1 - b ^ (m + 1))) ∧
    -Real.log (qPochInf (a : ℂ) (b : ℂ)).re =
      ∑' m : ℕ, a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1)) := by
  let f : ℕ → ℕ → ℝ := fun j m =>
    (a * b ^ j) ^ (m + 1) / ((m : ℝ) + 1)
  have hrow (j : ℕ) : HasSum (f j) (-Real.log (1 - a * b ^ j)) := by
    have hp : 0 < a * b ^ j := mul_pos ha (pow_pos hb j)
    have hlt : a * b ^ j < 1 := by
      linarith only [p1032_factor_pos a b ha ha1 hb hb1 j]
    have habs : |a * b ^ j| < 1 := by
      rw [abs_of_pos hp]
      exact hlt
    simpa only [f] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hf0 : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry f p := by
    rintro ⟨j,m⟩
    dsimp [Function.uncurry, f]
    positivity
  have hf : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg hf0).2
    refine ⟨fun j => (hrow j).summable, ?_⟩
    have hlog := (p1032_hasProd_log a b ha ha1 hb hb1).1.neg
    exact hlog.congr (fun j => (hrow j).tsum_eq.symm)
  have hcol (m : ℕ) : HasSum (fun j => f j m)
      (a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
    have hbpow : b ^ (m + 1) < 1 :=
      pow_lt_one₀ hb.le hb1 (by omega : m + 1 ≠ 0)
    have hgeom := (hasSum_geometric_of_lt_one (pow_nonneg hb.le (m + 1))
      hbpow).mul_left (a ^ (m + 1) / ((m : ℝ) + 1))
    have hs : HasSum
        (fun j : ℕ => (a ^ (m + 1) / ((m : ℝ) + 1)) * (b ^ (m + 1)) ^ j)
        (a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
      simpa only [div_eq_mul_inv] using hgeom
    refine hs.congr_fun ?_
    intro j
    dsimp [f]
    have he : (b ^ j) ^ (m + 1) = (b ^ (m + 1)) ^ j := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm j (m + 1)]
    rw [mul_pow, he]
    ring
  have hf' : Summable (fun p : ℕ × ℕ => f p.2 p.1) := hf.prod_symm
  have hcols : Summable (fun m : ℕ =>
      a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) :=
    (hf'.hasSum.prod_fiberwise hcol).summable
  refine ⟨hcols, ?_⟩
  calc
    -Real.log (qPochInf (a : ℂ) (b : ℂ)).re =
        -(∑' j : ℕ, Real.log (1 - a * b ^ j)) := by
      rw [p1032_poch_real a b ha ha1 hb hb1, Real.log_exp]
    _ = ∑' j : ℕ, -Real.log (1 - a * b ^ j) := by
      rw [tsum_neg]
    _ = ∑' j : ℕ, ∑' m : ℕ, f j m :=
      tsum_congr (fun j => (hrow j).tsum_eq.symm)
    _ = ∑' m : ℕ, ∑' j : ℕ, f j m := hf.tsum_comm.symm
    _ = _ := tsum_congr (fun m => (hcol m).tsum_eq)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  : Filter.Tendsto
    (fun q : ℝ => (1 - q) * Real.log
      (1 / (qPochInf (q : ℂ) ((q : ℂ) ^ 5) *
        qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5)) : ℂ).re)
    (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (Real.pi ^ 2 / 15)) := by
  let L1 : ℝ → ℝ := fun q => ∑' m : ℕ, q ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 5) ^ (m + 1))
  let L4 : ℝ → ℝ := fun q => ∑' m : ℕ, (q ^ 4) ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 5) ^ (m + 1))
  have h1 : Tendsto (fun q : ℝ => (1 - q) * L1 q)
      (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (Real.pi ^ 2 / 30)) := by
    have h := p1032_tannery_lambert 1 (by norm_num) (by norm_num)
    simpa [L1, one_mul] using h
  have h4 : Tendsto (fun q : ℝ => (1 - q) * L4 q)
      (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (Real.pi ^ 2 / 30)) := by
    have h := p1032_tannery_lambert 4 (by norm_num) (by norm_num)
    simpa [L4, ← pow_mul] using h
  have hcongr : (fun q : ℝ => (1 - q) * Real.log
        (1 / (qPochInf (q : ℂ) ((q : ℂ) ^ 5) *
          qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5)) : ℂ).re)
      =ᶠ[nhdsWithin (1 : ℝ) (Set.Ioo 0 1)]
      (fun q : ℝ => (1 - q) * L1 q + (1 - q) * L4 q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq0 : 0 < q := hq.1
    have hq1 : q < 1 := hq.2
    have hq5 : 0 < q ^ 5 := pow_pos hq0 5
    have hq51 : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
    have hq4 : 0 < q ^ 4 := pow_pos hq0 4
    have hq41 : q ^ 4 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
    let P1 : ℝ := Real.exp (∑' j : ℕ, Real.log (1 - q * (q ^ 5) ^ j))
    let P4 : ℝ := Real.exp (∑' j : ℕ, Real.log (1 - q ^ 4 * (q ^ 5) ^ j))
    have hz1 : qPochInf (q : ℂ) ((q : ℂ) ^ 5) = ((P1 : ℝ) : ℂ) := by
      have h := p1032_poch_ofReal q (q ^ 5) hq0 hq1 hq5 hq51
      rw [Complex.ofReal_pow] at h
      simpa [P1] using h
    have hz4 : qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5) = ((P4 : ℝ) : ℂ) := by
      have h := p1032_poch_ofReal (q ^ 4) (q ^ 5) hq4 hq41 hq5 hq51
      rw [Complex.ofReal_pow] at h
      simpa [P4] using h
    have hP1pos : 0 < P1 := Real.exp_pos _
    have hP4pos : 0 < P4 := Real.exp_pos _
    have hlog1 : -Real.log P1 = L1 q := by
      have h := (p1032_log_poch_lambert q (q ^ 5) hq0 hq1 hq5 hq51).2
      have hz1' : qPochInf (q : ℂ) ((q ^ 5 : ℝ) : ℂ) = ((P1 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_pow] using hz1
      rw [hz1', Complex.ofReal_re] at h
      simpa [L1] using h
    have hlog4 : -Real.log P4 = L4 q := by
      have h := (p1032_log_poch_lambert (q ^ 4) (q ^ 5) hq4 hq41 hq5 hq51).2
      have hz4' : qPochInf ((q ^ 4 : ℝ) : ℂ) ((q ^ 5 : ℝ) : ℂ) = ((P4 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_pow] using hz4
      rw [hz4', Complex.ofReal_re] at h
      simpa [L4] using h
    have hz : (1 / (qPochInf (q : ℂ) ((q : ℂ) ^ 5) *
        qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5) : ℂ)).re = 1 / (P1 * P4) := by
      rw [hz1, hz4]
      simp [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    have hlog : Real.log ((1 / (qPochInf (q : ℂ) ((q : ℂ) ^ 5) *
        qPochInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5) : ℂ)).re) = L1 q + L4 q := by
      rw [hz]
      rw [show (1 : ℝ) / (P1 * P4) = (P1 * P4)⁻¹ by ring]
      rw [Real.log_inv, Real.log_mul hP1pos.ne' hP4pos.ne']
      linarith [hlog1, hlog4]
    rw [hlog]
    ring
  have hsum : Tendsto (fun q : ℝ => (1 - q) * L1 q + (1 - q) * L4 q)
      (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (Real.pi ^ 2 / 30 + Real.pi ^ 2 / 30)) :=
    h1.add h4
  have hfin : Tendsto (fun q : ℝ => (1 - q) * L1 q + (1 - q) * L4 q)
      (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (Real.pi ^ 2 / 15)) := by
    convert hsum using 1
    ring
  exact hfin.congr' hcongr.symm
