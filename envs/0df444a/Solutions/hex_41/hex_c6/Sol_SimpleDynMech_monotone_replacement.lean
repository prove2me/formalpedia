-- Prove2me | solution 1 for SimpleDynMech.monotone_replacement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:08:56.979484+00:00
-- url     : https://prove2.me/submissions/27fbcc75-51ad-4b5e-b483-13f4088e2199

import Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue
import Theorems.hex_88.hex_1a.Thm_SimpleDynMech_lemma_1
import Definitions.hex_10.hex_5a.Def_SimpleDynMech_Mechanism
import Definitions.hex_f7.hex_66.Def_SimpleDynMech_Subdifferential

open SimpleDynMech MeasureTheory Set Filter
private abbrev D := Icc (0 : ℝ) 1

private theorem truth {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v : ℝ} (hv : v ∈ D) :
    utility M t v = bidPayoff M t v v (utility M (t+1) v) := by
  unfold utility
  conv_lhs => rw [show m.T - t = (m.T - (t+1))+1 by omega, utilityAux]
  rw [show m.T - (m.T - (t+1) + 1) = t by omega]
  apply IsGreatest.csSup_eq
  exact ⟨⟨v,hv,rfl⟩, fun _ ⟨b,hb,e⟩ => e ▸ hi t ht v hv b hb⟩

private theorem bid_le {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v b : ℝ} (hv : v ∈ D) (hb : b ∈ D) :
    bidPayoff M t v b (utility M (t+1) v) ≤ utility M t v := by
  rw [truth M hi ht hv]
  exact hi t ht v hv b hb

private theorem zeroU {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M) (t : ℕ) :
    utility M t 0 = 0 := by
  by_cases h : t < m.T
  · rw [truth M hi h (by simp [D] : (0:ℝ) ∈ D), bidPayoff, hp t h, zeroU M hi hp (t+1)]
    ring
  · simp [utility, Nat.sub_eq_zero_of_le (by omega : m.T ≤ t), utilityAux]
termination_by m.T - t

private noncomputable def qty {m : Market} (M : Mechanism m) (d : ℕ → ℝ) (t : ℕ) (v : ℝ) : ℝ :=
  if h : t < m.T then d t * M.r t v + (1-M.r t v) * qty M d (t+1) v else 0
termination_by m.T-t

private noncomputable abbrev Q {m : Market} (M : Mechanism m) := qty M m.δ
private noncomputable abbrev S {m : Market} (M : Mechanism m) := qty M (fun _ => 1)

private theorem qb {m : Market} (M : Mechanism m) (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    S M t v ∈ D ∧ 0 ≤ Q M t v ∧ ∀ k, k ≤ t → k < m.T →
      Q M t v ≤ m.δ k * S M t v := by
  by_cases ht : t < m.T
  · obtain ⟨hs,hq,hδ⟩ := qb M (t+1) hv
    have hr := M.r_mem t ht v hv
    have h := sub_nonneg.mpr hr.2
    simp only [Q,S,qty.eq_def M _ t v,dif_pos ht,one_mul]
    refine ⟨⟨add_nonneg hr.1 (mul_nonneg h hs.1),?_⟩,add_nonneg (mul_nonneg (m.δ_pos t ht).le hr.1) (mul_nonneg h hq),?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hs.2 h]
    · intro k hkt hk
      nlinarith only [mul_le_mul_of_nonneg_right (m.δ_antitone k t hkt ht) hr.1,
        mul_le_mul_of_nonneg_left (hδ k (by omega) hk) h]
  · simp [S,Q,qty.eq_def M _ t v,ht,D]
termination_by m.T-t

private theorem qslope {m : Market} (M : Mechanism m) (hi : IsIC M) (t : ℕ)
    {v : ℝ} (hv : v ∈ D) : Q M t v ∈ subdiffIcc (utility M t) v := by
  by_cases ht : t < m.T
  · rw [Q,qty.eq_def,dif_pos ht]
    exact (lemma_1 m M hi t ht).2.1 v hv _ (qslope M hi (t+1) hv)
  · intro w hw
    simp [Q,qty.eq_def M _ t v,ht,utility,Nat.sub_eq_zero_of_le (by omega : m.T ≤ t),utilityAux]
termination_by m.T-t

private theorem Qmono {m : Market} (M : Mechanism m) (hi : IsIC M) (t : ℕ) :
    MonotoneOn (Q M t) D := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|h
  · rfl
  · have h₁ := qslope M hi t hx y hy
    have h₂ := qslope M hi t hy x hx
    by_contra! hn
    nlinarith only [h₁,h₂,mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)]

private theorem ub {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M)
    {t : ℕ} (ht : t < m.T) {v : ℝ} (hv : v ∈ D) : utility M t v ∈ Icc 0 (m.δ t * v) := by
  have h0 : (0:ℝ) ∈ D := by simp [D]
  have h₁ := qslope M hi t h0 v hv
  have h₂ := qslope M hi t hv 0 h0
  rw [zeroU M hi hp] at h₁ h₂
  obtain ⟨hs,hq,h⟩ := qb M t hv
  have hq0 := (qb M t h0).2.1
  have he := (h t le_rfl ht).trans (by nlinarith only [mul_le_mul_of_nonneg_left hs.2 (m.δ_pos t ht).le] : _ ≤ m.δ t)
  constructor <;> nlinarith only [h₁,h₂,mul_nonneg hq0 hv.1,mul_le_mul_of_nonneg_right he hv.1]

open Classical in
private noncomputable def modR {m : Market} (M : Mechanism m) (t : ℕ) (v : ℝ) :=
  if Q M t v = m.δ t then 1 else M.r t v

open Classical in
private noncomputable def modP {m : Market} (M : Mechanism m) (t : ℕ) (v : ℝ) :=
  if Q M t v = m.δ t then m.δ t * v - utility M t v else M.p t v

private noncomputable def altered {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M) :
    Mechanism m where
  r := modR M
  p := modP M
  r_mem := by intro t ht v hv; unfold modR; split <;> simp_all [M.r_mem t ht v hv]
  p_mem := by
    intro t ht v hv
    unfold modP
    split
    · have h := ub M hi hp ht hv
      exact ⟨sub_nonneg.mpr h.2,by nlinarith only [h.1,hv.2,mul_le_mul_of_nonneg_right (m.δ_le_one t ht) hv.1]⟩
    · exact M.p_mem t ht v hv

private theorem modmono {m : Market} (M : Mechanism m) (hi : IsIC M) {t : ℕ} (ht : t < m.T) :
    MonotoneOn (modR M t) D := by
  intro x hx y hy hxy
  obtain rfl|hlt := hxy.eq_or_lt
  · rfl
  · have htop (v : ℝ) (hv : v ∈ D) (k : ℕ) (hk : t ≤ k) : Q M k v ≤ m.δ t := by
      obtain ⟨hs,_,h⟩ := qb M k hv
      exact (h t hk ht).trans (by nlinarith only [mul_le_mul_of_nonneg_left hs.2 (m.δ_pos t ht).le])
    unfold modR
    by_cases hyq : Q M t y = m.δ t
    · simp only [if_pos hyq]
      split <;> simp_all [(M.r_mem t ht x hx).2]
    · have hxq : Q M t x ≠ m.δ t := by
        have h := Qmono M hi t hx hy hxy
        have h' := htop y hy t le_rfl
        exact fun e => hyq (le_antisymm h' (e ▸ h))
      rw [if_neg hxq,if_neg hyq]
      have hnext : Q M (t+1) y < m.δ t := by
        apply lt_of_le_of_ne (htop y hy _ (by omega))
        intro e
        apply hyq
        rw [Q,qty.eq_def,dif_pos ht]
        change _ + _ * Q M (t+1) y = _
        rw [e]; ring
      have hsl := qslope M hi (t+1) hy x hx
      have hpos : 0 < m.δ t * (y-x) - (utility M (t+1) y - utility M (t+1) x) := by
        nlinarith only [hsl,mul_pos (sub_pos.mpr hnext) (sub_pos.mpr hlt)]
      have h₁ := hi t ht x hx y hy
      have h₂ := hi t ht y hy x hx
      unfold bidPayoff at h₁ h₂
      by_contra! hbad
      nlinarith only [h₁,h₂,mul_pos (sub_pos.mpr hbad) hpos]

private theorem altbid {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M)
    {t : ℕ} (ht : t < m.T) {v b : ℝ} (hv : v ∈ D) (hb : b ∈ D) :
    bidPayoff (altered M hi hp) t v b (utility M (t+1) v) ≤ utility M t v := by
  by_cases h : Q M t b = m.δ t
  · have hs := qslope M hi t hb v hv
    rw [h] at hs
    simp [bidPayoff,altered,modR,modP,h]
    linarith only [hs]
  · simpa [bidPayoff,altered,modR,modP,h] using bid_le M hi ht hv hb

private theorem alttruth {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M)
    {t : ℕ} (ht : t < m.T) {v : ℝ} (hv : v ∈ D) :
    bidPayoff (altered M hi hp) t v v (utility M (t+1) v) = utility M t v := by
  by_cases h : Q M t v = m.δ t
  · simp [bidPayoff,altered,modR,modP,h]
  · simpa [bidPayoff,altered,modR,modP,h] using (truth M hi ht hv).symm

private theorem altU {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M)
    (t : ℕ) {v : ℝ} (hv : v ∈ D) : utility (altered M hi hp) t v = utility M t v := by
  by_cases ht : t < m.T
  · conv_lhs =>
      unfold utility
      rw [show m.T-t = (m.T-(t+1))+1 by omega, utilityAux, show m.T-(m.T-(t+1)+1) = t by omega]
    change sSup ((fun b => bidPayoff _ t v b (utility (altered M hi hp) (t+1) v)) '' D) = _
    rw [altU M hi hp (t+1) hv]
    apply IsGreatest.csSup_eq
    exact ⟨⟨v,hv,alttruth M hi hp ht hv⟩,fun _ ⟨b,hb,e⟩ => e ▸ altbid M hi hp ht hv hb⟩
  · simp [utility,Nat.sub_eq_zero_of_le (by omega : m.T ≤ t),utilityAux]
termination_by m.T-t

private theorem altic {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M) : IsIC (altered M hi hp) := by
  intro t ht v hv b hb
  rw [altU M hi hp _ hv,alttruth M hi hp ht hv]
  exact altbid M hi hp ht hv hb

private theorem altmeas {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M) :
    IsAEMeasurableMech (altered M hi hp) := by
  intro t ht
  have hm := modmono M hi ht
  have pm : MonotoneOn (modP M t) D := by
    intro x hx y hy hxy
    have h := altbid M hi hp ht hx hy
    rw [← alttruth M hi hp ht hx] at h
    have hs := qslope M hi (t+1) hx 0 (by simp [D])
    rw [zeroU M hi hp] at hs
    obtain ⟨hs',_,hq⟩ := qb M (t+1) hx
    have hd : Q M (t+1) x ≤ m.δ t :=
      (hq t (by omega) ht).trans (by nlinarith only [mul_le_mul_of_nonneg_left hs'.2 (m.δ_pos t ht).le])
    dsimp only [bidPayoff,altered] at h
    have hnet : 0 ≤ m.δ t * x - utility M (t+1) x := by nlinarith only [hs,mul_le_mul_of_nonneg_right hd hx.1]
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr (hm hx hy hxy)) hnet]
  exact ⟨aemeasurable_restrict_of_monotoneOn measurableSet_Icc hm,
    aemeasurable_restrict_of_monotoneOn measurableSet_Icc pm⟩

private theorem altqty {m : Market} (M : Mechanism m) (hi : IsIC M) (hp : IsVP M)
    (t : ℕ) {v : ℝ} (hv : v ∈ D) :
    Q (altered M hi hp) t v = Q M t v ∧ S (altered M hi hp) t v = S M t v := by
  by_cases ht : t < m.T
  · obtain ⟨ihq,ihs⟩ := altqty M hi hp (t+1) hv
    by_cases h : Q M t v = m.δ t
    · have hb := qb M t hv
      have hs := hb.2.2 t le_rfl ht
      rw [h] at hs
      have he : S M t v = 1 := by
        apply le_antisymm hb.1.2
        by_contra! hn
        nlinarith only [hs,mul_pos (m.δ_pos t ht) (sub_pos.mpr hn)]
      rw [h,he]
      simp only [S,Q,qty.eq_def (altered M hi hp) _ t v,dif_pos ht]
      simp [altered,modR,h]
    · simp only [Q,S] at *
      simp only [qty.eq_def _ _ t v,dif_pos ht,ihq,ihs]
      simp [altered,modR,h,Q]
  · simp [Q,S,qty.eq_def _ _ t v,ht]
termination_by m.T-t

private theorem densInt {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M)
    {t : ℕ} (ht : t < m.T) : Integrable (presentDensity M t) (m.μ.restrict D) := by
  induction t with
  | zero => exact m.f_integrable 0 ht
  | succ t ih =>
    have ht' : t < m.T := by omega
    apply (m.f_integrable _ ht).add
    apply (ih ht').mul_bdd (c := 1) (aemeasurable_const.sub (ha t ht').1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with x hx
    have h := M.r_mem t ht' x hx
    change ‖1 - M.r t x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith [h.1]

private theorem total {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M)
    (g V : ℕ → ℝ → ℝ)
    (hg : ∀ t < m.T, AEMeasurable (g t) (m.μ.restrict D) ∧ MapsTo (g t) D D)
    (hV : ∀ t < m.T, ∀ v ∈ D, V t v = g t v + (1 - M.r t v) * V (t+1) v)
    (hend : ∀ v ∈ D, V m.T v = 0) :
    (∑ t ∈ Finset.range m.T, ∫ v in D, g t v * presentDensity M t v ∂m.μ) =
      ∫ v in D, ∑ t ∈ Finset.range m.T, V t v * m.f t v ∂m.μ := by
  rw [← integral_finsetSum]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    have H (n : ℕ) (hn : n ≤ m.T) :
        (∑ t ∈ Finset.range n, g t v * presentDensity M t v) +
          V n v * (presentDensity M n v - m.f n v) =
        ∑ t ∈ Finset.range n, V t v * m.f t v := by
      induction n with
      | zero => simp [presentDensity]
      | succ n ih =>
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        have h := ih (by omega)
        rw [hV n (by omega) v hv] at h ⊢
        rw [presentDensity]
        linarith only [h]
    simpa [hend v hv] using H m.T le_rfl
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    apply (densInt M ha ht').bdd_mul (c := 1) (hg t ht').1.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := m.μ) measurableSet_Icc] with v hv
    have h := (hg t ht').2 hv
    simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

private theorem rev_form {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M) (hi : IsIC M) :
    revenue M = ∫ v in D, ∑ t ∈ Finset.range m.T, (v * Q M t v - utility M t v) * m.f t v ∂m.μ := by
  apply total M ha M.p (fun t v => v * Q M t v - utility M t v)
  · exact fun t ht => ⟨(ha t ht).2,M.p_mem t ht⟩
  · intro t ht v hv
    rw [Q,qty.eq_def M _ t v,dif_pos ht,truth M hi ht hv]
    unfold bidPayoff
    ring
  · intro v hv
    simp [Q,qty.eq_def M _ m.T v,utility,utilityAux]

private theorem sold_form {m : Market} (M : Mechanism m) (ha : IsAEMeasurableMech M) :
    sold M = ∫ v in D, ∑ t ∈ Finset.range m.T, S M t v * m.f t v ∂m.μ := by
  apply total M ha M.r (S M)
  · exact fun t ht => ⟨(ha t ht).1,M.r_mem t ht⟩
  · intro t ht v hv
    simp [S,qty.eq_def M _ t v,ht]
  · intro v hv
    simp [S,qty.eq_def M _ m.T v]

theorem solution (m : Market) :
    ∀ M : Mechanism m, IsAEMeasurableMech M → IsIC M → IsVP M →
      ∃ Mbar : Mechanism m, IsAEMeasurableMech Mbar ∧ IsIC Mbar ∧ IsVP Mbar ∧
        (∀ t < m.T, MonotoneOn (Mbar.r t) (Icc (0 : ℝ) 1)) ∧
        revenue M ≤ revenue Mbar ∧ sold Mbar ≤ sold M := by
  intro M ha hi hp
  let A := altered M hi hp
  have ha' := altmeas M hi hp
  have hi' := altic M hi hp
  refine ⟨A,ha',hi',?_,fun _ ht => modmono M hi ht,?_,?_⟩
  · intro t ht
    change modP M t 0 = 0
    simp [modP,zeroU M hi hp,hp t ht]
  · apply le_of_eq
    rw [rev_form M ha hi,rev_form A ha' hi']
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    apply Finset.sum_congr rfl
    intro t ht
    rw [show Q A t v = Q M t v from (altqty M hi hp t hv).1,show utility A t v = utility M t v from altU M hi hp t hv]
  · apply le_of_eq
    rw [sold_form A ha',sold_form M ha]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    apply Finset.sum_congr rfl
    intro t ht
    rw [(altqty M hi hp t hv).2]
