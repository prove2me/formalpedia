-- Prove2me | Definitions.hex_f0.hex_bb.Def_RNotes_P2M_PartI_entry_6_3_1_ii_d2
-- name    : RNotes_P2M_PartI_entry_6_3_1_ii_d2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:48:07.969124+00:00
-- url     : https://prove2.me/theorems/f0bb92bd-8177-5143-9dbf-b2fa10d4d091
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_3_1_ii
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_3_1_ii` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_3_1_ii of the rnote repository at 4d5ddaa8.

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Mathlib
import Definitions.hex_31.hex_30.Def_RNotes_P2M_PartI_entry_6_3_1_ii

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_3_1_ii`

Title: Representation ii of the g ratio.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.3.1, p. 159, eq. (ii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section


private def e631iiW (b q : ℂ) (m : ℕ) : ℂ :=
  qPochhammerInfinity ((-b*q)*q^m) q

private theorem e631iiW_step (b q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    e631iiW b q m = (1+b*q^(m+1))*e631iiW b q (m+1) := by
  have h := qPochhammerInfinity_one_step ((-b*q)*q^m) q hq
  have hf : 1-(-b*q)*q^m = 1+b*q^(m+1) := by
    rw [pow_succ] <;> ring
  have ha : ((-b*q)*q^m)*q = (-b*q)*q^(m+1) := by
    rw [pow_succ] <;> ring
  rw [hf,ha] at h
  unfold e631iiW
  exact h

private theorem e631iiW_lim (b q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (e631iiW b q) atTop (𝓝 1) :=
  tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq

private theorem e631iiB_ne (b q : ℂ) (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0)
    (n : ℕ) : Upstream.finiteQPoch (-b*q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  change 1-(-b*q)*q^k ≠ 0
  rw [show 1-(-b*q)*q^k = 1+b*q^(k+1) by rw [pow_succ]; ring]
  exact hb k

private def e631iiTerm (b l q : ℂ) (m r k : ℕ) : ℂ :=
  l^k * q^(k*k+r*k) * e631iiW b q (m+k) / Upstream.finiteQPoch q q k

private def e631iiH (b l q : ℂ) (m r : ℕ) : ℂ :=
  ∑' k : ℕ, e631iiTerm b l q m r k

private theorem e631iiTerm_factor (b l q : ℂ) (m r k : ℕ) :
    e631iiTerm b l q m r k =
      Entry_1_6_1.squareTerm l q k * q^(r*k) * e631iiW b q (m+k) := by
  unfold e631iiTerm Entry_1_6_1.squareTerm
  rw [show k^2=k*k by ring, pow_add q (k*k) (r*k)]
  ring

private theorem e631iiW_bound (b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ‖e631iiW b q m‖ ≤ K := by
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto
    (e631iiW b q) (e631iiW_lim b q hq)).exists_norm_le
  exact ⟨K,(norm_nonneg _).trans (hK _ ⟨0,rfl⟩),
    fun m => hK _ ⟨m,rfl⟩⟩

private theorem e631iiTerm_bound (b l q : ℂ) (hq : ‖q‖ < 1)
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ m, ‖e631iiW b q m‖ ≤ K)
    (m r k : ℕ) :
    ‖e631iiTerm b l q m r k‖ ≤ K * ‖Entry_1_6_1.squareTerm l q k‖ := by
  have hp : ‖q^(r*k)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  rw [e631iiTerm_factor,norm_mul,norm_mul]
  calc
    _ ≤ (‖Entry_1_6_1.squareTerm l q k‖ * 1) * K :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
        (hK (m+k)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem e631ii_summable (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    Summable (e631iiTerm b l q m r) := by
  obtain ⟨K,hK0,hK⟩ := e631iiW_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  exact Summable.of_norm_bounded (hs.norm.mul_left K)
    (e631iiTerm_bound b l q hq K hK0 hK m r)

-- Removing the first factor of the infinite product shifts m.
private theorem e631iiH_bshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    e631iiH b l q m r =
      e631iiH b l q (m+1) r + (b*q^(m+1))*e631iiH b l q (m+1) (r+1) := by
  unfold e631iiH
  rw [← tsum_mul_left, ← (e631ii_summable b l q hq (m+1) r).tsum_add
    ((e631ii_summable b l q hq (m+1) (r+1)).mul_left (b*q^(m+1)))]
  apply tsum_congr
  intro k
  have hi : m+k+1 = m+1+k := by omega
  have hpow : q^(m+k+1) = q^(m+1)*q^k := by
    rw [← pow_add,hi]
  have he : q^(k*k+(r+1)*k) = q^(k*k+r*k)*q^k := by
    rw [← pow_add]
    congr 1
    ring
  simp only [e631iiTerm]
  rw [e631iiW_step b q hq (m+k),hpow,hi,he]
  ring

-- Subtraction of adjacent lambda shifts removes (1-q^k) from (q;q)_k.
private theorem e631iiH_lshift (b l q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    e631iiH b l q m r =
      e631iiH b l q m (r+1) + (l*q^(r+1))*e631iiH b l q (m+1) (r+2) := by
  have hs := e631ii_summable b l q hq m r
  have ht := e631ii_summable b l q hq m (r+1)
  have hdiff : e631iiH b l q m r - e631iiH b l q m (r+1) =
      (l*q^(r+1))*e631iiH b l q (m+1) (r+2) := by
    unfold e631iiH
    rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
    have hz : e631iiTerm b l q m r 0 - e631iiTerm b l q m (r+1) 0 = 0 := by
      simp [e631iiTerm]
    rw [hz,zero_add,← tsum_mul_left]
    apply tsum_congr
    intro k
    have hD : Upstream.finiteQPoch q q k ≠ 0 :=
      finiteEulerPochhammer_ne_zero q hq k
    have hf : 1-q*q^k ≠ 0 := eulerPochhammerFactor_ne_zero q hq k
    have hidx : m+(k+1) = m+1+k := by omega
    have hpow1 : q^((k+1)*(k+1)+r*(k+1)) =
        q^(r+1)*q^(k*k+(r+2)*k) := by
      rw [← pow_add]
      congr 1
      ring
    have hpow2 : q^((k+1)*(k+1)+(r+1)*(k+1)) =
        q^(r+1)*q^(k*k+(r+2)*k)*(q*q^k) := by
      rw [show q*q^k=q^(k+1) by rw [pow_succ'],← pow_add,← pow_add]
      congr 1
      ring
    simp only [e631iiTerm,hidx,hpow1,hpow2,pow_succ l,Upstream.finiteQPoch_succ]
    field_simp [hD,hf] <;> ring
  linear_combination hdiff

private abbrev e631iiu (b l q : ℂ) (n : ℕ) := l*q^n
private def e631iid (b q : ℂ) (n : ℕ) : ℂ :=
  if n=0 then 1 else 1+b*q^n

private def e631iiT (b l q : ℂ) (n : ℕ) : ℂ := e631iiH b l q (n-1) n

private theorem e631iiT_rec (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    e631iiT b l q n = e631iid b q n*e631iiT b l q (n+1) +
      e631iiu b l q (n+1)*e631iiT b l q (n+2) := by
  cases n with
  | zero =>
    simpa [e631iiT,e631iid,e631iiu] using e631iiH_lshift b l q hq 0 0
  | succ m =>
    have h1 := e631iiH_bshift b l q hq m (m+1)
    have h2 := e631iiH_lshift b l q hq (m+1) (m+1)
    simp only [e631iiT,e631iid,e631iiu,Nat.succ_ne_zero,if_false,
      Nat.add_sub_cancel, Nat.succ_sub_one]
    linear_combination h1 + h2

private theorem e631iiT_lim (b l q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (e631iiT b l q) atTop (𝓝 1) := by
  obtain ⟨K,hK0,hK⟩ := e631iiW_bound b q hq
  have hs : Summable (Entry_1_6_1.squareTerm l q) :=
    Entry_1_6_1.squareTerm_summable l q hq
  let g : ℕ → ℂ := fun k => if k=0 then 1 else 0
  have hg : HasSum g 1 := hasSum_ite_eq (0:ℕ) (1:ℂ)
  have hlim (k : ℕ) :
      Tendsto (fun n : ℕ => e631iiTerm b l q ((n-1)) n k) atTop (𝓝 (g k)) := by
    have hidx : Tendsto (fun n : ℕ => (n-1)+k) atTop atTop :=
      tendsto_atTop_atTop.2 fun B => ⟨B+1,fun n hn => by omega⟩
    have hw : Tendsto (fun n : ℕ => e631iiW b q ((n-1)+k)) atTop (𝓝 1) :=
      (e631iiW_lim b q hq).comp hidx
    by_cases hk : k=0
    · subst k
      have heq : (fun n : ℕ => e631iiTerm b l q ((n-1)) n 0) =
          (fun n : ℕ => e631iiW b q ((n-1)+0)) := by
        funext n
        simp [e631iiTerm,Upstream.finiteQPoch_zero]
      rw [heq]
      change Tendsto (fun n : ℕ => e631iiW b q ((n-1)+0)) atTop (𝓝 1)
      exact hw
    · have hidx' : Tendsto (fun n : ℕ => k*k+n*k) atTop atTop := by
        refine tendsto_atTop_atTop.2 (fun B => ⟨B,fun n hn => ?_⟩)
        have hh := Nat.mul_le_mul_left n (show 1≤k by omega)
        rw [mul_one] at hh
        omega
      have hp : Tendsto (fun n : ℕ => q^(k*k+n*k)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hidx'
      have h := (((tendsto_const_nhds (x:=l^k)).mul hp).mul hw).div_const
        (Upstream.finiteQPoch q q k)
      change Tendsto
        (fun n : ℕ => l^k*q^(k*k+n*k)*e631iiW b q ((n-1)+k) /
          Upstream.finiteQPoch q q k) atTop
        (𝓝 ((l^k*0)*1 / Upstream.finiteQPoch q q k)) at h
      simp only [g,if_neg hk]
      change Tendsto
        (fun n : ℕ => l^k*q^(k*k+n*k)*e631iiW b q ((n-1)+k) /
          Upstream.finiteQPoch q q k) atTop (𝓝 0)
      simpa only [mul_zero,zero_mul,zero_div] using h
  have hh := tendsto_tsum_of_dominated_convergence (hs.norm.mul_left K)
    hlim (Filter.Eventually.of_forall fun n k =>
      e631iiTerm_bound b l q hq K hK0 hK ((n-1)) n k)
  rw [hg.tsum_eq] at hh
  change Tendsto (fun n : ℕ => ∑' k : ℕ, e631iiTerm b l q ((n-1)) n k)
    atTop (𝓝 1)
  exact hh

-- Bridge the generated finite product to the audited upstream product.
private theorem e631ii_qPoch (a q : ℂ) (n : ℕ) :
    qPoch a q n = Upstream.finiteQPoch a q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range a q n).symm

private theorem e631ii_back_succ (n : ℕ) :
    Entry_1_6_1.backwardTriangular (n+1) =
      Entry_1_6_1.backwardTriangular n+n := by
  have ha := Entry_1_6_1.backwardTriangular_add n
  have hb := Entry_1_6_1.backwardTriangular_add (n+1)
  have hc := RNotesQseries.triangular_succ n
  change RNotesQseries.triangular (n+1) =
    RNotesQseries.triangular n+(n+1) at hc
  omega

private theorem e631ii_product (l q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (l*q^k)) =
      l^n*q^Entry_1_6_1.backwardTriangular n := by
  induction n with
  | zero => simp [Entry_1_6_1.backwardTriangular]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,e631ii_back_succ,
      pow_add q (Entry_1_6_1.backwardTriangular n) n,pow_succ l]
    ring

private theorem e631ii_numerator (l q : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, ((0:ℂ)+l*q^k)) * q^(n*(n+1)/2) =
      l^n*q^(n*n) := by
  have ha := Entry_1_6_1.backwardTriangular_add n
  have hb := RNotesQseries.two_mul_triangular n
  change Entry_1_6_1.backwardTriangular n+n = n*(n+1)/2 at ha
  change 2*(n*(n+1)/2)=n*(n+1) at hb
  have hc : n*(n+1)=n*n+n := by ring
  have he : Entry_1_6_1.backwardTriangular n+n*(n+1)/2=n*n := by
    omega
  simp only [zero_add,e631ii_product]
  calc
    _ = l^n*(q^Entry_1_6_1.backwardTriangular n*q^(n*(n+1)/2)) := by ring
    _ = _ := by rw [← pow_add,he]

private theorem e631ii_term_original (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (r k : ℕ) :
    e631iiTerm b l q 0 r k =
      e631iiW b q 0 * ch6Term 0 b (l*q^r) q k := by
  have hw : e631iiW b q 0 = Upstream.finiteQPoch (-b*q) q k*e631iiW b q k := by
    unfold e631iiW
    rw [pow_zero,mul_one]
    exact qPochhammerInfinity_eq_finite_mul_shift (-b*q) q hq k
  have hD := finiteEulerPochhammer_ne_zero q hq k
  have hB := e631iiB_ne b q hb k
  unfold e631iiTerm ch6Term
  simp only [Nat.zero_add]
  rw [e631ii_numerator (l*q^r) q k, e631ii_qPoch q q k,
    e631ii_qPoch (-b*q) q k, hw,
    mul_pow l (q^r) k,← pow_mul q r k,pow_add q (k*k) (r*k)]
  have hB' : Upstream.finiteQPoch (-(q*b)) q k ≠ 0 := by
    rw [show -(q*b) = -b*q by ring]
    exact hB
  field_simp [hD,hB] <;> ring <;>
    simp only [mul_assoc, mul_inv_cancel₀ hB', mul_one]

private theorem e631iiH_original (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (r : ℕ) :
    e631iiH b l q 0 r = e631iiW b q 0 * ch6G 0 b (l*q^r) q := by
  unfold e631iiH ch6G
  rw [← tsum_mul_left]
  exact tsum_congr (e631ii_term_original b l q hq hb r)

end

/-- The values `ch6G 0 b l q` and `ch6G 0 b (l q) q` do not vanish together when `l q ≠ 0`:
the sequence `Tₘ` of the convergence argument satisfies `Tₘ = dₘ Tₘ₊₁ + l qᵐ⁺¹ Tₘ₊₂`, its first
two terms are these values times a nonzero product, and it tends to `1`. -/
theorem ch6G_adjacent_ne_zero (b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hl : l ≠ 0) (hq0 : q ≠ 0) :
    ch6G 0 b l q ≠ 0 ∨ ch6G 0 b (l * q) q ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  obtain ⟨h0, h1⟩ := h
  have hT0 : e631iiT b l q 0 = 0 := by
    change e631iiH b l q 0 0 = 0
    rw [e631iiH_original b l q hq hb 0, pow_zero, mul_one, h0, mul_zero]
  have hT1 : e631iiT b l q 1 = 0 := by
    change e631iiH b l q 0 1 = 0
    rw [e631iiH_original b l q hq hb 1, pow_one, h1, mul_zero]
  have hall : ∀ m : ℕ, e631iiT b l q m = 0 ∧ e631iiT b l q (m+1) = 0 := by
    intro m
    induction m with
    | zero => exact ⟨hT0, hT1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := e631iiT_rec b l q hq m
      rw [ih.1, ih.2, mul_zero, zero_add] at hrec
      have hu : e631iiu b l q (m+1) ≠ 0 := mul_ne_zero hl (pow_ne_zero _ hq0)
      exact (mul_eq_zero.mp hrec.symm).resolve_left hu
  have hz : Tendsto (e631iiT b l q) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun m => (hall m).1.symm)
  exact one_ne_zero (tendsto_nhds_unique (e631iiT_lim b l q hq) hz)



end RamanujanLostNotebook.PartI


