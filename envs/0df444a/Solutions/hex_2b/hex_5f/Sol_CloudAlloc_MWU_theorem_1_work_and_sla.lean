-- Prove2me | solution 1 for CloudAlloc.MWU.theorem_1_work_and_sla
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T13:49:45.231486+00:00
-- url     : https://prove2.me/submissions/d03d6614-a843-4935-a09f-675f65c7abd2

import Mathlib
import Definitions.hex_18.hex_89.Def_CloudAlloc_MWU_totalWork
import Theorems.hex_91.hex_20.Thm_CloudAlloc_MWU_proposition_1b_kl_proj_form
import Theorems.hex_ff.hex_0d.Thm_CloudAlloc_MWU_lemma_1_boost
import Theorems.hex_5c.hex_be.Thm_CloudAlloc_MWU_sla_cap_comparison
import Theorems.hex_0d.hex_34.Thm_CloudAlloc_MWU_theorem_4_sla_delay

open CloudAlloc.MWU
namespace ExcessMWU
set_option autoImplicit false
set_option maxHeartbeats 1000000
/- Queue identities, elementary run bounds, the busy-user argument and
   prefix comparisons adapted from shivm, Prove2Me submission
   456d4838-ce3d-4df1-a95f-0f9699b5e3ce (Apache-2.0).
   The work estimate below uses the actual parameter ε throughout. -/
theorem mem_trunc {N : ℕ} {ε η : ℝ} {β : Fin N → ℝ} {L h : ℕ → Fin N → ℝ}
    (hrun : IsAlg1Run N ε η β L h) : ∀ t, (∑ k, h t k = 1) ∧ ∀ k, ε / N ≤ h t k := by
  intro t
  unfold IsAlg1Run at hrun
  cases t with
  | zero => exact hrun.1
  | succ t => exact (hrun.2 t).1

theorem gain_le {N : ℕ} (ε : ℝ) (β : Fin N → ℝ) (h L : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N)
    (hN : (0 : ℝ) < N) : gain N ε β h L t i ≤ 1 + ε ^ 2 / (8 * N) := by
  have : 0 ≤ ε ^ 2 / (8 * N) := by positivity
  unfold gain
  split_ifs <;> linarith

theorem queue_nonneg {N : ℕ} (h L : ℕ → Fin N → ℝ) : ∀ t i, 0 ≤ queue h L t i := by
  intro t i
  cases t with
  | zero => exact le_refl _
  | succ t => exact le_max_left _ _

theorem queue_succ {N : ℕ} (h L : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) :
    queue h L (t + 1) i = queue h L t i + L t i - work h L t i := by
  show max 0 (L t i + queue h L t i - h t i) = _
  unfold work
  by_cases hc : h t i ≤ L t i + queue h L t i
  · rw [min_eq_left hc, max_eq_right (show (0 : ℝ) ≤ L t i + queue h L t i - h t i by linarith)]
    ring
  · push Not at hc
    rw [min_eq_right hc.le, max_eq_left (show L t i + queue h L t i - h t i ≤ 0 by linarith)]
    ring

theorem cum_work {N : ℕ} (h L : ℕ → Fin N → ℝ) (i : Fin N) : ∀ k,
    ∑ t ∈ Finset.range k, work h L t i = ∑ t ∈ Finset.range k, L t i - queue h L k i := by
  intro k
  induction k with
  | zero =>
    show (∑ t ∈ Finset.range 0, work h L t i) = ∑ t ∈ Finset.range 0, L t i - 0
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, queue_succ]
    ring

theorem h_pos {N : ℕ} (hN : 2 ≤ N) {ε η : ℝ} (hε : 0 < ε) {β : Fin N → ℝ}
    {L h : ℕ → Fin N → ℝ} (hrun : IsAlg1Run N ε η β L h) : ∀ t k, 0 < h t k := by
  intro t k
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact lt_of_lt_of_le (div_pos hε hNpos) ((mem_trunc hrun t).2 k)

theorem h_le_one {N : ℕ} (hN : 2 ≤ N) {ε η : ℝ} (hε : 0 < ε) {β : Fin N → ℝ}
    {L h : ℕ → Fin N → ℝ} (hrun : IsAlg1Run N ε η β L h) (t : ℕ) (k : Fin N) : h t k ≤ 1 := by
  calc h t k ≤ ∑ j, h t j :=
        Finset.single_le_sum (fun j _ => (h_pos hN hε hrun t j).le) (Finset.mem_univ k)
    _ = 1 := (mem_trunc hrun t).1

theorem work_nonneg {N : ℕ} (hN : 2 ≤ N) {ε η : ℝ} (hε : 0 < ε) {β : Fin N → ℝ}
    {L h : ℕ → Fin N → ℝ} (hL : ∀ t i, 0 ≤ L t i) (hrun : IsAlg1Run N ε η β L h)
    (t : ℕ) (k : Fin N) : 0 ≤ work h L t k := by
  unfold work
  exact le_min (h_pos hN hε hrun t k).le (by linarith [hL t k, queue_nonneg h L t k])

theorem work_le {N : ℕ} (h L : ℕ → Fin N → ℝ) (t : ℕ) (k : Fin N) : work h L t k ≤ h t k :=
  min_le_left _ _

theorem theta_small {N : ℕ} (hN : 2 ≤ N) {ε η : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hη : 0 < η) (hη' : η ≤ 1 / 3) :
    0 ≤ η * (ε ^ 2 / (8 * (N : ℝ))) ∧ η * (ε ^ 2 / (8 * (N : ℝ))) ≤ 1 / 100 := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ ε ^ 2 / (8 * (N : ℝ)) := by positivity
  have h1 : ε ^ 2 ≤ 1 / 100 := by nlinarith
  have h2 : ε ^ 2 / (8 * (N : ℝ)) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨mul_nonneg hη.le h0, ?_⟩
  have : η * (ε ^ 2 / (8 * (N : ℝ))) ≤ ε ^ 2 / (8 * (N : ℝ)) :=
    mul_le_of_le_one_left h0 (by linarith)
  linarith

theorem busy {N : ℕ} (hN : 2 ≤ N) {ε η : ℝ} (hε : 0 < ε) {β : Fin N → ℝ}
    {L : ℕ → Fin N → ℝ} (hL : ∀ t i, 0 ≤ L t i) {h : ℕ → Fin N → ℝ}
    (hrun : IsAlg1Run N ε η β L h) (T sstar S : ℕ)
    (hG : IsGreatest {s : ℕ | s ≤ T ∧ ∑ t ∈ Finset.range s, ∑ i, L t i ≤
        ∑ t ∈ Finset.range (s + S), ∑ i, work h L t i} sstar)
    (r : ℕ) (hr : sstar < r) (hrT : r ≤ T) :
    ∃ i, ∀ r' ∈ Finset.Icc r (r + S), 0 < queue h L r' i := by
  by_contra hno
  push Not at hno
  choose ri hri hq using hno
  have hwork : ∀ t k, 0 ≤ work h L t k := fun t k => work_nonneg hN hε hL hrun t k
  have hq0 : ∀ i, queue h L (ri i) i = 0 := fun i => le_antisymm (hq i) (queue_nonneg h L _ i)
  have hper : ∀ i, ∑ t ∈ Finset.range r, L t i ≤ ∑ t ∈ Finset.range (r + S), work h L t i := by
    intro i
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hri i)
    have e := cum_work h L i (ri i)
    rw [hq0 i, sub_zero] at e
    calc ∑ t ∈ Finset.range r, L t i ≤ ∑ t ∈ Finset.range (ri i), L t i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h1)
            (fun t _ _ => hL t i)
      _ = ∑ t ∈ Finset.range (ri i), work h L t i := e.symm
      _ ≤ ∑ t ∈ Finset.range (r + S), work h L t i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h2)
            (fun t _ _ => hwork t i)
  have hmem : r ∈ {s : ℕ | s ≤ T ∧ ∑ t ∈ Finset.range s, ∑ i, L t i ≤
      ∑ t ∈ Finset.range (s + S), ∑ i, work h L t i} := by
    rw [Set.mem_ofPred_eq]
    refine ⟨hrT, ?_⟩
    calc ∑ t ∈ Finset.range r, ∑ i, L t i = ∑ i, ∑ t ∈ Finset.range r, L t i := Finset.sum_comm
      _ ≤ ∑ i, ∑ t ∈ Finset.range (r + S), work h L t i := Finset.sum_le_sum (fun i _ => hper i)
      _ = ∑ t ∈ Finset.range (r + S), ∑ i, work h L t i := Finset.sum_comm
  have := hG.2 hmem
  omega

theorem upper_work {N : ℕ} (g L : ℕ → Fin N → ℝ) (T sstar : ℕ) (hsT : sstar ≤ T) (B : ℝ)
    (hg : ∀ t, sstar ≤ t → t < T → ∑ i, g t i ≤ B) :
    totalWork g L T ≤ ∑ t ∈ Finset.range sstar, ∑ i, L t i + B * ((T : ℝ) - sstar) := by
  unfold totalWork
  rw [← Finset.sum_range_add_sum_Ico _ hsT]
  have h1 : ∑ t ∈ Finset.range sstar, ∑ i, work g L t i ≤
      ∑ t ∈ Finset.range sstar, ∑ i, L t i := by
    calc ∑ t ∈ Finset.range sstar, ∑ i, work g L t i
        = ∑ i, ∑ t ∈ Finset.range sstar, work g L t i := Finset.sum_comm
      _ ≤ ∑ i, ∑ t ∈ Finset.range sstar, L t i := by
          apply Finset.sum_le_sum
          intro i _
          rw [cum_work g L i sstar]
          linarith [queue_nonneg g L sstar i]
      _ = ∑ t ∈ Finset.range sstar, ∑ i, L t i := Finset.sum_comm
  have h2 : ∑ t ∈ Finset.Ico sstar T, ∑ i, work g L t i ≤ ∑ t ∈ Finset.Ico sstar T, B := by
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_Ico] at ht
    calc ∑ i, work g L t i ≤ ∑ i, g t i := Finset.sum_le_sum (fun i _ => work_le g L t i)
      _ ≤ B := hg t ht.1 ht.2
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hsT] at h2
  linarith

theorem lower_pre {N : ℕ} {ε η : ℝ} {β : Fin N → ℝ} {L h : ℕ → Fin N → ℝ}
    (hrun : IsAlg1Run N ε η β L h) (sstar S : ℕ)
    (hP : ∑ t ∈ Finset.range sstar, ∑ i, L t i ≤
      ∑ t ∈ Finset.range (sstar + S), ∑ i, work h L t i) :
    ∑ t ∈ Finset.range sstar, ∑ i, L t i - S ≤ ∑ t ∈ Finset.range sstar, ∑ i, work h L t i := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : sstar ≤ sstar + S)] at hP
  have h2 : ∑ t ∈ Finset.Ico sstar (sstar + S), ∑ i, work h L t i ≤
      ∑ t ∈ Finset.Ico sstar (sstar + S), (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro t _
    calc ∑ i, work h L t i ≤ ∑ i, h t i := Finset.sum_le_sum (fun i _ => work_le h L t i)
      _ = 1 := (mem_trunc hrun t).1
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    show sstar + S - sstar = S by omega] at h2
  linarith

variable {N : ℕ} {ε η : ℝ} {β : Fin N → ℝ} {L h : ℕ → Fin N → ℝ}

noncomputable def excess (ε : ℝ) (h L : ℕ → Fin N → ℝ) (t : ℕ) (i : Fin N) : ℝ :=
  if 0 < queue h L t i then 0 else h t i - ε / N

lemma expSmall {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) : Real.exp x ≤ 1+2*x := by
  have ht := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at ht
  have ht' := (le_inv_comm₀ (by linarith : 0 < -x+1) (Real.exp_pos x)).mp ht
  refine ht'.trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

structure Run (N : ℕ) (ε η : ℝ) (β : Fin N → ℝ) (L h : ℕ → Fin N → ℝ) : Prop where
  hn : 2 ≤ N
  ep : 0 < ε
  eu : ε ≤ 1/10
  et : 0 < η
  eh : η ≤ 1/3
  b0 : ∀ i, 0 ≤ β i
  bs : ∑ i, β i ≤ 1
  l0 : ∀ t i, 0 ≤ L t i
  run : IsAlg1Run N ε η β L h

namespace Run
variable (R : Run N ε η β L h)
include R

lemma active (t : ℕ) (i : Fin N) (hq : 0 < queue h L t i) :
    h t i * (1 - 2*(η * (ε^2/(8*N)))) ≤ h (t+1) i := by
  have hb := (lemma_1_boost R.hn R.ep R.eu R.et R.eh R.b0 R.bs R.l0 R.run).2
  rcases lt_or_ge (h t i) (β i) with hl | hl
  · refine le_trans (mul_le_of_le_one_right (h_pos R.hn R.ep R.run t i).le ?_) (hb.1 t i hq hl)
    have := R.et; exact sub_le_self _ (by positivity)
  · convert hb.2 t i hq hl using 1
    ring

/-- Compare an unclipped coordinate to the busy user. The common normalizing
factor cancels, even if the busy user itself is clipped. -/
lemma relative (t : ℕ) (i j : Fin N) (hj : h (t+1) j ≠ ε/N) :
    h t i / h (t+1) i * h (t+1) j ≤
      h t j * Real.exp (η * gain N ε β h L t j - η * gain N ε β h L t i) := by
  have hp := h_pos R.hn R.ep R.run
  obtain ⟨μ,hμ,hout,hx⟩ := proposition_1b_kl_proj_form R.hn R.ep
    (by linarith [R.eu]) (fun k => mul_pos (hp t k) (Real.exp_pos _)) (R.run.2 t)
  have hj0 := hout j (by simp [hj])
  rw [div_mul_eq_mul_div,div_le_iff₀ (hp _ _)]
  rw [hx j,hx i,hj0,Real.exp_zero,Real.exp_sub]
  have hi := hx i
  generalize (1 - ε / N * _ : ℝ) / _ = C at hi ⊢
  have hC : 0 < C := by
    by_contra! hc
    have ht := mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (mul_pos (hp t i) (Real.exp_pos (η * gain N ε β h L t i))) (Real.exp_pos (μ i))).le hc
    linarith [hp (t+1) i]
  have hpos := hp t i
  have hjp := hp t j
  field_simp
  have h1 := Real.one_le_exp_iff.mpr (hμ i)
  nlinarith

lemma step (t : ℕ) (i : Fin N) (hq : 0 < queue h L t i) :
    η/2 * (∑ j, excess ε h L t j) ≤ Real.log (h (t+1) i) - Real.log (h t i) +
        4*(η * (ε^2/(8*N))) := by
  let θ := η * (ε^2/(8*N))
  let r := h t i / h (t+1) i
  have hp := h_pos R.hn R.ep R.run
  have hη := R.et
  have hη' := R.eh
  have hε := R.ep
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := R.hn; omega)
  obtain ⟨hθ,hθ'⟩ := theta_small R.hn hε R.eu hη hη'
  change 0 ≤ θ at hθ
  change θ ≤ 1/100 at hθ'
  have hr : r ≤ 1 + 4*θ := by
    apply (div_le_iff₀ (hp (t+1) i)).mpr
    have ha : h t i * (1 - 2*θ) ≤ h (t+1) i := R.active t i hq
    calc
      _ ≤ (1+4*θ)*(h t i*(1-2*θ)) := by
        have h1 : 1 ≤ (1+4*θ)*(1-2*θ) := by nlinarith
        linarith [mul_le_mul_of_nonneg_right h1 (hp t i).le]
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
  have hgi : 1 ≤ gain N ε β h L t i := by
    unfold gain; rw [if_pos hq]; split
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_rfl
  have hpt (j : Fin N) : r*h (t+1) j ≤ (1+4*θ)*h t j - η/2*excess ε h L t j := by
    have hjp := hp t j
    have hf := (mem_trunc R.run t).2 j
    by_cases hj : h (t+1) j = ε/N
    · rw [hj]
      have he : excess ε h L t j ≤ h t j - ε/N := by
        unfold excess; split <;> linarith
      have hh := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ ε/(N:ℝ))
      nlinarith [mul_le_mul_of_nonneg_left he hη.le,
        mul_nonneg (show 0 ≤ 1+4*θ-η/2 by linarith) (sub_nonneg.mpr hf)]
    apply (R.relative t i j hj).trans
    unfold excess
    split
    · have hg : η * gain N ε β h L t j - η * gain N ε β h L t i ≤ θ := by
        unfold θ
        linarith [mul_le_mul_of_nonneg_left (gain_le ε β h L t j hN) hη.le,
          mul_le_mul_of_nonneg_left hgi hη.le]
      have he := (Real.exp_le_exp.mpr hg).trans (expSmall hθ (by linarith))
      nlinarith
    next hjq =>
      have hz : gain N ε β h L t j = 0 := if_neg hjq
      have he : Real.exp (-η) ≤ 1 - η/2 := by
        rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) (show 0 ≤ 1-η/2 by linarith)]
      have he' := (Real.exp_le_exp.mpr (show η * gain N ε β h L t j - η * gain N ε β h L t i ≤ -η by
        rw [hz]; nlinarith)).trans he
      nlinarith [mul_nonneg hη.le (by positivity : 0 ≤ ε/(N:ℝ))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
      (mem_trunc R.run t).1,(mem_trunc R.run (t+1)).1] at hs
  have hl := Real.log_le_sub_one_of_pos (div_pos (hp t i) (hp (t+1) i))
  rw [Real.log_div (hp t i).ne' (hp (t+1) i).ne'] at hl
  change _ ≤ r-1 at hl
  change _ ≤ _ + 4*θ
  linarith

lemma waste (t : ℕ) (i : Fin N) (hq : 0 < queue h L (t+1) i) :
    1 - ε + ε/N - 2*(η*(ε^2/(8*N))) - (∑ j, work h L t j) ≤
      (∑ j, excess ε h L t j) + (∑ j, excess ε h L (t+1) j) := by
  let θ := η*(ε^2/(8*N))
  have he := R.ep
  have hη := R.et
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := R.hn; omega)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have he0 (u : ℕ) (j : Fin N) : 0 ≤ excess ε h L u j := by
    unfold excess; split; exact le_rfl
    exact sub_nonneg.mpr ((mem_trunc R.run u).2 j)
  have aux (j : Fin N) : h t j - work h L t j ≤
      ε/N - (if j = i then ε/N else 0) + 2*θ*h t j +
        excess ε h L t j + excess ε h L (t+1) j := by
    have hh := mul_nonneg (show 0 ≤ 2*θ by positivity) (h_pos R.hn he R.run t j).le
    by_cases hnext : 0 < queue h L (t+1) j
    · change 0 < max 0 (L t j + queue h L t j - h t j) at hnext
      have hw : work h L t j = h t j := min_eq_left (by
        have := (lt_max_iff.mp hnext).resolve_left (lt_irrefl _); linarith)
      rw [hw]
      have hf : 0 < ε/(N:ℝ) := by positivity
      split <;> linarith [he0 t j, he0 (t+1) j]
    have hne : j ≠ i := by rintro rfl; exact hnext hq
    rw [if_neg hne]
    have hw := work_nonneg R.hn he R.l0 R.run t j
    by_cases hnow : 0 < queue h L t j
    · have hb : h t j * (1-2*θ) ≤ h (t+1) j := R.active t j hnow
      have he1 := he0 t j
      rw [show excess ε h L (t+1) j = h (t+1) j - ε/N from if_neg hnext]
      linarith
    · rw [show excess ε h L t j = h t j - ε/N from if_neg hnow]
      linarith [he0 (t+1) j]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => aux j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,← Finset.mul_sum,(mem_trunc R.run t).1,
    mul_div_cancel₀ _ hn.ne'] at hs
  change 1 - ε + ε/N - 2*θ - _ ≤ _
  linarith

lemma drift (t : ℕ) (i : Fin N) (hq : 0 < queue h L t i) (hq' : 0 < queue h L (t+1) i) :
    η/2 * (1-ε - ∑ j, work h L t j) + η*(ε/N)/4 ≤
      (Real.log (h (t+1) i) + Real.log (h (t+1+1) i)) -
      (Real.log (h t i) + Real.log (h (t+1) i)) := by
  let θ := η*(ε^2/(8*N))
  have he := R.ep
  have hη := R.et
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := R.hn; omega)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hθ' : θ ≤ η*(ε/N)/80 := by
    unfold θ
    have hu := R.eu
    field_simp
    nlinarith
  have h1 := R.step t i hq
  have h2 := R.step (t+1) i hq'
  have h3 := mul_le_mul_of_nonneg_left (R.waste t i hq') hη.le
  have h4 : η*θ ≤ θ := mul_le_of_le_one_left hθ (by linarith [R.eh])
  unfold θ at h4 hθ' hθ
  linarith

lemma interval (r m : ℕ) (i : Fin N)
    (hq : ∀ u ∈ Finset.Icc r (r+m), 0 < queue h L u i) :
    η/2 * ((1-ε)*m - ∑ t ∈ Finset.Ico r (r+m), ∑ j, work h L t j) + m*(η*(ε/N)/4) ≤
      (Real.log (h (r+m) i) + Real.log (h (r+m+1) i)) -
      (Real.log (h r i) + Real.log (h (r+1) i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha := ih (fun u hu => hq u (by simp only [Finset.mem_Icc] at *; omega))
    have hb := R.drift (r+m) i (hq _ (Finset.mem_Icc.mpr (by omega))) (hq _ (Finset.mem_Icc.mpr (by omega)))
    rw [show r+m.succ = r+m+1 by omega,Finset.sum_Ico_succ_top (by omega : r ≤ r+m)]
    push_cast
    linarith

lemma fullBlock (r S : ℕ) (i : Fin N) (hq : ∀ u ∈ Finset.Icc r (r+S), 0 < queue h L u i)
    (hsize : 2*Real.log ((N:ℝ)/ε) ≤ S*(η*(ε/N)/4)) :
    (1-ε)*S ≤ ∑ t ∈ Finset.Ico r (r+S), ∑ j, work h L t j := by
  have ht := R.interval r S i hq
  have he := R.ep
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := R.hn; omega)
  have hlo (t : ℕ) : -Real.log ((N:ℝ)/ε) ≤ Real.log (h t i) := by
    rw [← Real.log_inv,inv_div]
    exact Real.log_le_log (by positivity) ((mem_trunc R.run t).2 i)
  have hhi (t : ℕ) : Real.log (h t i) ≤ 0 :=
    Real.log_nonpos (h_pos R.hn he R.run t i).le (h_le_one R.hn he R.run t i)
  apply le_of_mul_le_mul_left _ (half_pos R.et)
  linarith [hlo r,hlo (r+1),hhi (r+S),hhi (r+S+1)]

lemma suffix (s T S : ℕ) (hs : s ≤ T) (hS : 0 < S)
    (hsize : 2*Real.log ((N:ℝ)/ε) ≤ S*(η*(ε/N)/4))
    (hG : IsGreatest {s : ℕ | s ≤ T ∧ ∑ t ∈ Finset.range s, ∑ i, L t i ≤
        ∑ t ∈ Finset.range (s + S), ∑ i, work h L t i} s) :
    (1-ε)*((T:ℝ)-s) - S - 1 ≤ ∑ t ∈ Finset.Ico s T, ∑ i, work h L t i := by
  have hw (t : ℕ) : 0 ≤ ∑ i, work h L t i :=
    Finset.sum_nonneg fun i _ => work_nonneg R.hn R.ep R.l0 R.run t i
  have aux (d : ℕ) : ∀ r : ℕ, s < r → r+d = T →
      (1-ε)*d - S ≤ ∑ t ∈ Finset.Ico r T, ∑ i, work h L t i := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro r hr hd
      by_cases h : d ≤ S
      · apply le_trans _ (Finset.sum_nonneg fun t _ => hw t)
        have : (d:ℝ) ≤ S := by exact_mod_cast h
        linarith [mul_nonneg R.ep.le (Nat.cast_nonneg (α := ℝ) d)]
      obtain ⟨i,hq⟩ := busy R.hn R.ep R.l0 R.run T s S hG r hr (by omega)
      have hb := R.fullBlock r S i hq hsize
      have hl := ih (d-S) (by omega) (r+S) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : S ≤ d)] at hl
      rw [← Finset.sum_Ico_consecutive _ (by omega : r ≤ r+S) (by omega : r+S ≤ T)]
      linarith
  rcases eq_or_lt_of_le hs with he | he
  · subst T; simp; linarith [Nat.cast_nonneg (α := ℝ) S]
  have hh := aux (T-(s+1)) (s+1) (by omega) (by omega)
  rw [Nat.cast_sub he, Nat.cast_succ] at hh
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_left (by omega : s ≤ s+1) : Finset.Ico (s+1) T ⊆ Finset.Ico s T)
    (fun t _ _ => hw t))
  linarith [R.ep]

lemma workGuarantee (T : ℕ) (hs : ℕ → Fin N → ℝ)
    (hhs : ∀ t < T, (∀ i, 0 ≤ hs t i) ∧ ∑ i, hs t i ≤ 1) :
    (1-ε)*totalWork hs L T - 2000*(N:ℝ)/(ε^2*η)*Real.log ((N:ℝ)/ε) ≤ totalWork h L T := by
  have he := R.ep
  have he' := R.eu
  have hη := R.et
  have hn : (2:ℝ) ≤ N := by exact_mod_cast R.hn
  have hn' : (0:ℝ) < N := by linarith
  have hlog : (1:ℝ) ≤ Real.log ((N:ℝ)/ε) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    apply Real.exp_one_lt_d9.le.trans
    rw [le_div_iff₀ he]
    linarith
  let u := 8 * Real.log ((N:ℝ)/ε) / (η * (ε/N))
  let S := ⌈u⌉₊
  have hu : 1 ≤ u := by
    apply (le_div_iff₀ (by positivity : 0 < η * (ε/(N:ℝ)))).mpr
    have h1 : ε/(N:ℝ) ≤ 1 := by rw [div_le_iff₀ hn']; linarith
    linarith [mul_le_of_le_one_right hη.le h1,R.eh]
  have hs0 : u ≤ (S:ℝ) := Nat.le_ceil _
  have hS : 0 < S := by exact_mod_cast (show (0:ℝ) < S by linarith)
  have hsize : 2*Real.log ((N:ℝ)/ε) ≤ S*(η*(ε/N)/4) := by
    have := (div_le_iff₀ (by positivity : 0 < η * (ε/(N:ℝ)))).mp hs0
    linarith
  have hbound : 2*(S:ℝ)+1 ≤ 2000*(N:ℝ)/(ε^2*η)*Real.log ((N:ℝ)/ε) := by
    have hceil : (S:ℝ) < u+1 := Nat.ceil_lt_add_one (by linarith)
    apply le_trans (show 2*(S:ℝ)+1 ≤ 5*u by linarith)
    unfold u
    have hp : 0 < Real.log ((N:ℝ)/ε) := by linarith
    field_simp
    linarith
  have hGr : IsGreatest {s : ℕ | s ≤ T ∧ ∑ t ∈ Finset.range s, ∑ i, L t i ≤
      ∑ t ∈ Finset.range (s + S), ∑ i, work h L t i}
      (Nat.findGreatest (fun s => ∑ t ∈ Finset.range s, ∑ i, L t i ≤
        ∑ t ∈ Finset.range (s + S), ∑ i, work h L t i) T) := by
    have hP0 : ∑ t ∈ Finset.range 0, ∑ i, L t i ≤
        ∑ t ∈ Finset.range (0 + S), ∑ i, work h L t i := by
      rw [Finset.sum_range_zero]
      exact Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun i _ => work_nonneg R.hn he R.l0 R.run t i))
    refine ⟨⟨Nat.findGreatest_le T, Nat.findGreatest_spec (P := fun s => ∑ t ∈ Finset.range s,
      ∑ i, L t i ≤ ∑ t ∈ Finset.range (s + S), ∑ i, work h L t i) (Nat.zero_le T) hP0⟩, ?_⟩
    intro s hs'
    exact Nat.le_findGreatest (P := fun s => ∑ t ∈ Finset.range s,
      ∑ i, L t i ≤ ∑ t ∈ Finset.range (s + S), ∑ i, work h L t i) hs'.1 hs'.2
  generalize (Nat.findGreatest (fun s => ∑ t ∈ Finset.range s, ∑ i, L t i ≤
        ∑ t ∈ Finset.range (s + S), ∑ i, work h L t i) T)
      = sstar at hGr
  have hsT : sstar ≤ T := hGr.1.1
  have hPs := hGr.1.2
  have hupp := upper_work hs L T sstar hsT 1 (fun t _ ht => (hhs t ht).2)
  have hl := lower_pre R.run sstar S hPs
  have hr := R.suffix sstar T S hsT hS hsize hGr
  have hpos : 0 ≤ ∑ t ∈ Finset.range sstar, ∑ i, L t i :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ => R.l0 t i
  unfold totalWork at *
  rw [← Finset.sum_range_add_sum_Ico (fun t => ∑ i, work h L t i) hsT]
  linarith [mul_nonneg he.le hpos, mul_le_mul_of_nonneg_left hupp (show 0 ≤ 1-ε by linarith)]
end Run
end ExcessMWU

theorem solution {N : ℕ} (hN : 2 ≤ N) {ε η : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hη : 0 < η) (hη' : η < 1 / 3)
    {β : Fin N → ℝ} (hβ : ∀ i, 2 * ε / N ≤ β i) (hβsum : ∑ i, β i ≤ 1)
    {L : ℕ → Fin N → ℝ} (hL : ∀ t i, 0 ≤ L t i) {h : ℕ → Fin N → ℝ}
    (hrun : IsAlg1Run N ε η β L h) :
    (∀ (T : ℕ) (hs : ℕ → Fin N → ℝ), (∀ t < T, (∀ i, 0 ≤ hs t i) ∧ ∑ i, hs t i ≤ 1) →
        (1 - ε) * totalWork hs L T - 2000 * (N : ℝ) / (ε ^ 2 * η) * Real.log ((N : ℝ) / ε)
          ≤ totalWork h L T) ∧
      (∀ (i : Fin N) (t : ℕ) (h' : ℕ → Fin N → ℝ), (∀ τ, 0 ≤ h' τ i ∧ h' τ i ≤ β i) →
        (1 - 2 * ε) * userWork h' L i t
            - β i * (32 * (N : ℝ) ^ 2 / (ε ^ 3 * η) * Real.log ((N : ℝ) / ε))
          ≤ userWork h L i t) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb (i : Fin N) : 0 ≤ β i := le_trans (by positivity) (hβ i)
  have R : ExcessMWU.Run N ε η β L h := ⟨hN,hε,hε',hη,hη'.le,hb,hβsum,hL,hrun⟩
  refine ⟨R.workGuarantee,?_⟩
  have hcap (j : Fin N) : Real.exp (η * (1 + ε ^ 2 / (8 * (N : ℝ)))) * ε / N ≤ β j := by
    obtain ⟨_,hsmall⟩ := ExcessMWU.theta_small hN hε hε' hη hη'.le
    have he : η * (1+ε^2/(8*(N:ℝ))) ≤ 1/2 := by linarith
    have he' : Real.exp (η*(1+ε^2/(8*(N:ℝ)))) ≤ 2 :=
      (ExcessMWU.expSmall (by positivity) he).trans (by linarith)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he' hε.le) hn.le).trans (hβ j)
  intro i t g hg
  let u : ℕ → Fin N → ℝ := fun _ k => (1-2*ε)*β k
  have h1 := (theorem_4_sla_delay hN hε hε' hη hη'.le hcap hβsum hL hrun i u (fun _ => rfl)).2 t
  have h2 := sla_cap_comparison (c := 1-2*ε) (by linarith) (by linarith) hL i
    (h' := u) hg (fun _ => rfl) t
  exact le_trans (sub_le_sub h2 le_rfl) h1
