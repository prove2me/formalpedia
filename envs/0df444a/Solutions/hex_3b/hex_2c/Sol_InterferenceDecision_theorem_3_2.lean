-- Prove2me | solution 1 for InterferenceDecision.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:47:07.169927+00:00
-- url     : https://prove2.me/submissions/194c477b-c81a-422f-8ecc-61a2a5c2397d

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform
import Theorems.hex_98.hex_b8.Thm_InterferenceDecision_fmc_lln
import Theorems.hex_51.hex_ff.Thm_InterferenceDecision_conv_inProb_comp2
import Theorems.hex_7b.hex_cc.Thm_InterferenceDecision_bd_pasta
import Theorems.hex_58.hex_42.Thm_InterferenceDecision_bd_ctmcStationary_spec
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal
namespace P32p
open InterferenceDecision
section generic
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
lemma probOf_false {X : Type*} [Fintype X] (w : X → ℝ) : probOf w (fun _ => False) = 0 := by
  classical
  simp [probOf]
lemma convInProb_const (w : ∀ N, Ω N → ℝ) (d : ℕ → ℝ) (c : ℝ) (hd : Tendsto d atTop (𝓝 c)) :
    ConvInProb w (fun N _ => d N) c := by
  intro ε hε
  have : ∀ᶠ N in atTop, |d N - c| < ε := by
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hd) ε hε
    exact eventually_atTop.2 ⟨N0, fun N hN => by simpa [Real.dist_eq] using hN0 N hN⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with N hN
  have : (fun _ : Ω N => ε < |d N - c|) = fun _ => False := by
    funext _; simp only [eq_iff_iff, iff_false, not_lt]; exact hN.le
  rw [this, probOf_false]
lemma cp2 (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ) (c d : ℝ)
    (F : ℝ → ℝ → ℝ) (hF : ContinuousAt (Function.uncurry F) (c, d))
    (hf : ConvInProb w f c) (hg : ConvInProb w g d) (e : ℝ) (he : F c d = e) :
    ConvInProb w (fun N ω => F (f N ω) (g N ω)) e := by
  subst he; exact conv_inProb_comp2 w hw0 f g c d F hF hf hg
lemma convInProb_ev (w : ∀ N, Ω N → ℝ) (f g : ∀ N, Ω N → ℝ) (c : ℝ) (hf : ConvInProb w f c)
    (h : ∀ᶠ N in atTop, ∀ ω, f N ω = g N ω) : ConvInProb w g c := by
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [h] with N hN
  simp only [hN]
lemma convInProb_transport {Ω' : ℕ → Type*} [∀ N, Fintype (Ω' N)] (e : ∀ N, Ω N ≃ Ω' N)
    (w : ∀ N, Ω' N → ℝ) (f : ∀ N, Ω' N → ℝ) (c : ℝ)
    (h : ConvInProb (fun N s => w N (e N s)) (fun N s => f N (e N s)) c) : ConvInProb w f c := by
  classical
  intro ε hε
  refine (h ε hε).congr' (Eventually.of_forall fun N => ?_)
  unfold probOf
  exact Equiv.sum_comp (e N) (fun ω => if ε < |f N ω - c| then w N ω else 0)
end generic
variable {K : ℕ}
def extv (v : Fin (K + 1) → ℝ) (j : ℕ) : ℝ := if h : j < K + 1 then v ⟨j, h⟩ else 0
@[simp] lemma extv_coe (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) : extv v m = v m := by
  simp [extv, m.isLt]
noncomputable def Mn (lam : ℝ) (t : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if k ≤ m then (∏ κ ∈ Ioc k m, t κ / (lam + t κ)) * (lam / (lam + t k)) else 0
lemma interKernel_eq (P : Platform K) (m k : Fin (K + 1)) :
    P.interKernel m k = Mn P.lam (extv P.tau) m k := by
  unfold Platform.interKernel Mn
  have hle : (k ≤ m) ↔ ((k : ℕ) ≤ m) := Fin.le_iff_val_le_val
  by_cases h : k ≤ m
  · rw [if_pos h, if_pos (hle.1 h), extv_coe]
    congr 1
    refine Finset.prod_bij (fun κ _ => (κ : ℕ)) ?_ ?_ ?_ ?_
    · intro κ hκ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      simp only [Finset.mem_Ioc]
      exact ⟨hκ.1, hκ.2⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro b hb
      simp only [Finset.mem_Ioc] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.lt_def.2 hb.1, Fin.le_iff_val_le_val.2 hb.2⟩
    · intro κ _; simp
  · rw [if_neg h, if_neg (fun h' => h (hle.2 h'))]
section nat
variable (lam : ℝ) (t : ℕ → ℝ)
lemma Mn_gt {m k : ℕ} (h : m < k) : Mn lam t m k = 0 := by
  simp [Mn]; omega
lemma Mn_self (m : ℕ) : Mn lam t m m = lam / (lam + t m) := by
  simp [Mn]
lemma Mn_succ {m k : ℕ} (h : k ≤ m) :
    Mn lam t (m + 1) k = t (m + 1) / (lam + t (m + 1)) * Mn lam t m k := by
  simp only [Mn, if_pos h, if_pos (Nat.le_succ_of_le h), Finset.prod_Ioc_succ_top h]
  ring
lemma Mn_nonneg (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (m k : ℕ) : 0 ≤ Mn lam t m k := by
  unfold Mn
  split_ifs
  · apply mul_nonneg
    · apply Finset.prod_nonneg; intro κ _
      exact div_nonneg (ht κ) (by linarith [ht κ])
    · exact div_nonneg hl.le (by linarith [ht k])
  · rfl
lemma Mn_rowsum (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (ht0 : t 0 = 0) (m : ℕ) :
    ∑ k ∈ range (m + 1), Mn lam t m k = 1 := by
  induction m with
  | zero => simp [Mn, ht0, hl.ne']
  | succ m ih =>
    rw [Finset.sum_range_succ, Mn_self]
    rw [Finset.sum_congr rfl (fun k hk => Mn_succ lam t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))),
      ← Finset.mul_sum, ih]
    have : lam + t (m + 1) ≠ 0 := by linarith [ht (m + 1)]
    field_simp
    ring
end nat
section plat
variable (P : Platform K) (hP : P.Valid)
include hP
lemma tau_nonneg (k : Fin (K + 1)) : 0 ≤ P.tau k := by
  by_cases h : k = 0
  · rw [h, hP.2.2.2.2.1]
  · exact (hP.2.2.2.2.2.1 k h).le
lemma extv_tau_nonneg (j : ℕ) : 0 ≤ extv P.tau j := by
  unfold extv; split_ifs
  · exact tau_nonneg P hP _
  · rfl
lemma interKernel_nonneg (m k : Fin (K + 1)) : 0 ≤ P.interKernel m k := by
  rw [interKernel_eq]; exact Mn_nonneg _ _ hP.2.1 (extv_tau_nonneg P hP) _ _
lemma interKernel_rowsum (m : Fin (K + 1)) : ∑ k, P.interKernel m k = 1 := by
  simp_rw [interKernel_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k => Mn P.lam (extv P.tau) m k) (K + 1)]
  have hm : (m : ℕ) + 1 ≤ K + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  rw [Mn_rowsum _ _ hP.2.1 (extv_tau_nonneg P hP) (by simp [extv, hP.2.2.2.2.1]) m]
  rw [Finset.sum_eq_zero (fun k hk => Mn_gt _ _ (by simp at hk; omega)), add_zero]
lemma interKernel_zero_pos (m : Fin (K + 1)) : 0 < P.interKernel m 0 := by
  unfold Platform.interKernel
  rw [if_pos (Fin.zero_le m)]
  apply mul_pos
  · apply Finset.prod_pos; intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    have := hP.2.2.2.2.2.1 κ (ne_of_gt hκ.1)
    exact div_pos this (by linarith [hP.2.1])
  · rw [hP.2.2.2.2.1, add_zero]; exact div_pos hP.2.1 hP.2.1
lemma p_nonneg (z : Bool) (k : Fin (K + 1)) : 0 ≤ P.p z k := by
  have hb : BookingAssumption (P.p z) := by
    cases z
    · exact hP.2.2.1
    · exact hP.2.2.2.1
  rw [← hb.2.1]; exact hb.1.antitone (Fin.le_last k)
lemma p_le_one (z : Bool) (k : Fin (K + 1)) : P.p z k ≤ 1 := by
  cases z
  · exact hP.2.2.1.2.2 k
  · exact hP.2.2.2.1.2.2 k
lemma p_pos (z : Bool) (k : Fin (K + 1)) (hk : (k : ℕ) < K) : 0 < P.p z k := by
  have hb : BookingAssumption (P.p z) := by
    cases z
    · exact hP.2.2.1
    · exact hP.2.2.2.1
  rw [← hb.2.1]; exact hb.1 (Fin.lt_iff_val_lt_val.2 (by simpa using hk))
lemma p_last (z : Bool) : P.p z (Fin.last K) = 0 := by
  cases z
  · exact hP.2.2.1.2.1
  · exact hP.2.2.2.1.2.1
end plat
lemma bernPmf_nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (b : Bool) : 0 ≤ bernPmf r b := by
  cases b <;> simp [bernPmf] <;> linarith
lemma bernPmf_sum (r : ℝ) : ∑ b, bernPmf r b = 1 := by simp [bernPmf]
lemma book_conv (ν q f : Fin (K + 1) → ℝ) (hqK : q (Fin.last K) = 0) :
    ∑ x, ∑ y : Bool, ν x * bernPmf (q x) y * f (Platform.postState x y) =
      ∑ m, Platform.bookStep ν q m * f m := by
  have hL : ∀ x, ∑ y : Bool, ν x * bernPmf (q x) y * f (Platform.postState x y) =
      ν x * (1 - q x) * f x + ν x * q x * f (Platform.postState x true) := by
    intro x; simp [bernPmf, Platform.postState]; ring
  have hR : ∀ m, Platform.bookStep ν q m * f m =
      ν m * (1 - q m) * f m + (if m = 0 then 0 else ν (m - 1) * q (m - 1) * f m) := by
    intro m; unfold Platform.bookStep
    by_cases h : m = 0
    · subst h; simp
    · simp only [if_neg h]; ring
  simp_rw [hL, hR, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [if_pos rfl]
  simp only [hqK, mul_zero, zero_mul, add_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_neg (Fin.succ_ne_zero j)]
  have h1 : (j.succ - 1 : Fin (K + 1)) = j.castSucc := by
    ext; rw [Fin.coe_sub_one, if_neg (Fin.succ_ne_zero j)]; simp
  have h2 : Platform.postState j.castSucc true = j.succ := by
    ext; simp [Platform.postState]
  rw [h1, h2]
end P32p
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal
namespace P32p
open InterferenceDecision
variable {K : ℕ}
abbrev St (K : ℕ) := Fin (K + 1) × Bool × Bool
noncomputable def Tk (P : Platform K) (a : ℝ) : Matrix (St K) (St K) ℝ :=
  fun s s' => P.interKernel (Platform.postState s.1 s.2.2) s'.1 *
    (bernPmf a s'.2.1 * bernPmf (P.p s'.2.1 s'.1) s'.2.2)
noncomputable def mu0 (P : Platform K) (a : ℝ) (ν : Fin (K + 1) → ℝ) (s : St K) : ℝ :=
  ν s.1 * (bernPmf a s.2.1 * bernPmf (P.p s.2.1 s.1) s.2.2)
noncomputable def phi (P : Platform K) (a : ℝ) (s : St K) : ℝ :=
  P.piA a s.1 * (bernPmf a s.2.1 * bernPmf (P.p s.2.1 s.1) s.2.2)
def eqv (K N : ℕ) : (Fin N → St K) ≃ Platform.ExpOutcome K N where
  toFun s := (fun i => (s i).1, fun i => (s i).2.1, fun i => (s i).2.2)
  invFun ω := fun i => (ω.1 i, ω.2.1 i, ω.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
lemma shift_prod {N : ℕ} (g : Fin N → ℝ) :
    (if h : 0 < N then g ⟨0, h⟩ else 1) *
      ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then g ⟨i + 1, h⟩ else 1) = ∏ i, g i := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ, dif_pos (Nat.succ_pos n)]
    simp only [Fin.coe_castSucc, Fin.val_last, lt_self_iff_false, dif_neg, not_false_eq_true,
      mul_one]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [dif_pos (by omega)]; rfl
noncomputable def pathW (P : Platform K) (a : ℝ) (ν : Fin (K + 1) → ℝ) (N : ℕ)
    (s : Fin N → St K) : ℝ :=
  (if h : 0 < N then mu0 P a ν (s ⟨0, h⟩) else 1) *
    ∏ i : Fin N, if h : (i : ℕ) + 1 < N then Tk P a (s i) (s ⟨i + 1, h⟩) else 1
lemma weight_eq (P : Platform K) (a : ℝ) (ν : Fin (K + 1) → ℝ) (N : ℕ) (s : Fin N → St K) :
    pathW P a ν N s = P.expWeight a ν N (eqv K N s) := by
  set G : Fin N → ℝ := fun i => bernPmf a (s i).2.1 * bernPmf (P.p (s i).2.1 (s i).1) (s i).2.2
    with hG
  set Mi : Fin N → ℝ := fun i => if h : (i : ℕ) + 1 < N then
      P.interKernel (Platform.postState (s i).1 (s i).2.2) (s ⟨i + 1, h⟩).1 else 1 with hMi
  have h1 : (if h : 0 < N then mu0 P a ν (s ⟨0, h⟩) else 1) =
      (if h : 0 < N then ν (s ⟨0, h⟩).1 else 1) * (if h : 0 < N then G ⟨0, h⟩ else 1) := by
    split_ifs <;> simp [mu0, hG]
  have h2 : ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then Tk P a (s i) (s ⟨i + 1, h⟩) else 1) =
      (∏ i, Mi i) * ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then G ⟨i + 1, h⟩ else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hMi, hG]
    split_ifs <;> simp [Tk]
  have h3 := shift_prod G
  have hGp : ∏ i, G i = (∏ i, bernPmf a (s i).2.1) *
      ∏ i, bernPmf (P.p (s i).2.1 (s i).1) (s i).2.2 := by
    rw [hG, Finset.prod_mul_distrib]
  unfold pathW
  rw [h1, h2]
  unfold Platform.expWeight Platform.pathWeight bernWeight
  simp only [eqv, Equiv.coe_fn_mk]
  calc (if h : 0 < N then ν (s ⟨0, h⟩).1 else 1) * (if h : 0 < N then G ⟨0, h⟩ else 1) *
        ((∏ i, Mi i) * ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then G ⟨i + 1, h⟩ else 1))
      = (if h : 0 < N then ν (s ⟨0, h⟩).1 else 1) * (∏ i, Mi i) *
        ((if h : 0 < N then G ⟨0, h⟩ else 1) *
          ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then G ⟨i + 1, h⟩ else 1)) := by ring
    _ = _ := by rw [h3, hGp]; simp only [hMi]; ring
section chain
variable (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
include hP ha0 ha1
lemma Tk_nonneg (s s' : St K) : 0 ≤ Tk P a s s' :=
  mul_nonneg (interKernel_nonneg P hP _ _)
    (mul_nonneg (bernPmf_nonneg a ha0.le ha1.le _)
      (bernPmf_nonneg _ (p_nonneg P hP _ _) (p_le_one P hP _ _) _))
lemma Tk_stoch : IsStochastic (Tk P a) := by
  refine ⟨Tk_nonneg P hP a ha0 ha1, fun s => ?_⟩
  simp only [Tk, Fintype.sum_prod_type, ← Finset.mul_sum, bernPmf_sum, mul_one]
  exact interKernel_rowsum P hP _
lemma Tk_doeblin : ∃ δ : ℝ, 0 < δ ∧ ∀ s, δ ≤ Tk P a s ((0 : Fin (K + 1)), true, true) := by
  set c := Finset.univ.inf' Finset.univ_nonempty (fun m => P.interKernel m 0) with hc
  have hc0 : 0 < c := by
    rw [hc, Finset.lt_inf'_iff]; intro m _; exact interKernel_zero_pos P hP m
  have hK : ((0 : Fin (K + 1)) : ℕ) < K := by simp; exact hP.1
  have hp1 : 0 < P.p true 0 := p_pos P hP true 0 hK
  refine ⟨c * (a * P.p true 0), by positivity, fun s => ?_⟩
  simp only [Tk, bernPmf, if_true]
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ _)) (by positivity)
lemma qa_pos (k : Fin (K + 1)) (hk : (k : ℕ) < K) : 0 < P.qa a k := by
  unfold Platform.qa
  have h0 := p_pos P hP false k hk
  have h1 := p_pos P hP true k hk
  simp only [Platform.p] at h0 h1
  simp at h0 h1
  nlinarith
lemma qa_last : P.qa a (Fin.last K) = 0 := by
  unfold Platform.qa
  rw [hP.2.2.1.2.1, hP.2.2.2.1.2.1]; ring
lemma piA_spec : (∀ k, 0 < P.piA a k) ∧ ∑ k, P.piA a k = 1 := by
  have := bd_ctmcStationary_spec (fun k => P.lam * P.qa a k) P.tau
    (fun k hk => mul_pos hP.2.1 (qa_pos P hP a ha0 ha1 k hk)) hP.2.2.2.2.2.1
  exact ⟨this.1, this.2.1⟩
lemma bern_mix (x : Fin (K + 1)) (y : Bool) :
    ∑ z : Bool, bernPmf a z * bernPmf (P.p z x) y = bernPmf (P.qa a x) y := by
  cases y <;> simp [bernPmf, Platform.p, Platform.qa] <;> ring
lemma phi_stat : IsStationaryDist (Tk P a) (phi P a) := by
  obtain ⟨hpos, hsum⟩ := piA_spec P hP a ha0 ha1
  refine ⟨fun s => ?_, ?_, fun s' => ?_⟩
  · exact mul_nonneg (hpos _).le (mul_nonneg (bernPmf_nonneg a ha0.le ha1.le _)
      (bernPmf_nonneg _ (p_nonneg P hP _ _) (p_le_one P hP _ _) _))
  · simp only [phi, Fintype.sum_prod_type, ← Finset.mul_sum, bernPmf_sum, mul_one, hsum]
  · have key : ∑ s, phi P a s * Tk P a s s' =
        (∑ x, ∑ y : Bool, P.piA a x * bernPmf (P.qa a x) y *
          P.interKernel (Platform.postState x y) s'.1) *
          (bernPmf a s'.2.1 * bernPmf (P.p s'.2.1 s'.1) s'.2.2) := by
      simp only [phi, Tk, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← bern_mix P hP a ha0 ha1 x y, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [key, book_conv _ _ (fun m => P.interKernel m s'.1) (qa_last P hP a ha0 ha1)]
    have hp := bd_pasta P hP (P.qa a) (qa_pos P hP a ha0 ha1) (qa_last P hP a ha0 ha1) s'.1
    unfold Platform.piA
    rw [hp]; rfl
lemma mu0_prob (ν : Fin (K + 1) → ℝ) (hν : IsProbVec ν) : IsProbVec (mu0 P a ν) := by
  refine ⟨fun s => ?_, ?_⟩
  · exact mul_nonneg (hν.1 _) (mul_nonneg (bernPmf_nonneg a ha0.le ha1.le _)
      (bernPmf_nonneg _ (p_nonneg P hP _ _) (p_le_one P hP _ _) _))
  · simp only [mu0, Fintype.sum_prod_type, ← Finset.mul_sum, bernPmf_sum, mul_one, hν.2]
lemma lln_exp (ν : Fin (K + 1) → ℝ) (hν : IsProbVec ν) (f : St K → ℝ) :
    ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν N)
      (fun N ω => (∑ i, f (ω.1 i, ω.2.1 i, ω.2.2 i)) / N) (∑ s, phi P a s * f s) := by
  apply convInProb_transport (fun N => eqv K N)
  obtain ⟨δ, hδ, hD⟩ := Tk_doeblin P hP a ha0 ha1
  have h := fmc_lln (Tk P a) (Tk_stoch P hP a ha0 ha1) _ δ hδ hD (phi P a)
    (phi_stat P hP a ha0 ha1) (mu0 P a ν) (mu0_prob P hP a ha0 ha1 ν hν) f
  have hw : (fun N (s : Fin N → St K) => P.expWeight a ν N (eqv K N s)) =
      fun N s => (if h : 0 < N then mu0 P a ν (s ⟨0, h⟩) else 1) *
        ∏ i : Fin N, if h : (i : ℕ) + 1 < N then Tk P a (s i) (s ⟨i + 1, h⟩) else 1 := by
    funext N s; exact (weight_eq P a ν N s).symm
  rw [hw]
  exact h
lemma expWeight_nonneg (ν : Fin (K + 1) → ℝ) (hν : IsProbVec ν) (N : ℕ)
    (ω : Platform.ExpOutcome K N) : 0 ≤ P.expWeight a ν N ω := by
  have := weight_eq P a ν N ((eqv K N).symm ω)
  rw [Equiv.apply_symm_apply] at this
  rw [← this]
  unfold pathW
  apply mul_nonneg
  · split_ifs
    · exact (mu0_prob P hP a ha0 ha1 ν hν).1 _
    · exact zero_le_one
  · apply Finset.prod_nonneg; intro i _
    split_ifs
    · exact Tk_nonneg P hP a ha0 ha1 _ _
    · exact zero_le_one
end chain
end P32p
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal
namespace P32p
open InterferenceDecision
lemma nTreat_eq {N : ℕ} (ζ : Fin N → Bool) : (nTreat ζ : ℝ) = ∑ i, zr (ζ i) := by
  unfold nTreat; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]
lemma nCtrl_eq {N : ℕ} (ζ : Fin N → Bool) : (nCtrl ζ : ℝ) = N - ∑ i, zr (ζ i) := by
  unfold nCtrl; rw [Finset.card_filter]; push_cast
  have : ∀ i, (if ζ i = false then (1 : ℝ) else 0) = 1 - zr (ζ i) := by
    intro i; cases ζ i <;> simp [zr]
  simp_rw [this]
  rw [Finset.sum_sub_distrib]; simp
lemma sum_wsq_expand {N : ℕ} (v Y : Fin N → ℝ) (c : ℝ) :
    ∑ i, v i * (Y i - c) ^ 2 = ∑ i, v i * Y i ^ 2 - 2 * c * ∑ i, v i * Y i + c ^ 2 * ∑ i, v i := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; ring
lemma vt (n m S1 S2 : ℝ) (hn : 0 < n) :
    n * ((S2 - 2 * (S1 / m) * S1 + (S1 / m) ^ 2 * m) / (m * (m - 1))) =
      ((S2 / n) / (m / n) - ((S1 / n) / (m / n)) ^ 2) / (m / n - 1 / n) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hm1 : m = 1
  · subst hm1; simp
  have h1 : m - 1 ≠ 0 := sub_ne_zero.2 hm1
  have h2 : m / n - 1 / n ≠ 0 := by
    rw [← sub_div]; exact div_ne_zero h1 hn.ne'
  field_simp
  ring
lemma zr_sq (b : Bool) : zr b ^ 2 = zr b := by cases b <;> simp [zr]
noncomputable def Phi (u z b e : ℝ) : ℝ :=
  (u / z - (u / z) ^ 2) / (z - e) + (b / (1 - z) - (b / (1 - z)) ^ 2) / ((1 - z) - e)
lemma nvar_eq {N : ℕ} (hN : 0 < N) (Z y : Fin N → Bool) :
    (N : ℝ) * varHat Z (fun i => zr (y i)) =
      Phi ((∑ i, zr (Z i) * zr (y i)) / N) ((∑ i, zr (Z i)) / N)
        ((∑ i, (1 - zr (Z i)) * zr (y i)) / N) (1 / N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  set A := ∑ i, zr (Z i) * zr (y i) with hA
  set B := ∑ i, (1 - zr (Z i)) * zr (y i) with hB
  set n1 := ∑ i, zr (Z i) with hn1
  have e1 : ∑ i, zr (Z i) * (zr (y i) - ybar1 Z (fun i => zr (y i))) ^ 2 =
      A - 2 * (A / n1) * A + (A / n1) ^ 2 * n1 := by
    rw [sum_wsq_expand]
    simp only [zr_sq, ybar1, nTreat_eq]
    rfl
  have e0 : ∑ i, (1 - zr (Z i)) * (zr (y i) - ybar0 Z (fun i => zr (y i))) ^ 2 =
      B - 2 * (B / (N - n1)) * B + (B / (N - n1)) ^ 2 * (N - n1) := by
    rw [sum_wsq_expand]
    have : ∑ i, (1 - zr (Z i)) = N - n1 := by rw [Finset.sum_sub_distrib]; simp [hn1]
    simp only [zr_sq, ybar0, nCtrl_eq, this]
    rfl
  unfold varHat
  rw [e1, e0, nTreat_eq, nCtrl_eq, ← hn1, mul_add, vt _ _ _ _ hn, vt _ _ _ _ hn]
  unfold Phi
  have : (N - n1) / N = 1 - n1 / N := by field_simp
  rw [this]
lemma V_eq {K : ℕ} (P : Platform K) (a : ℝ) (hs : ∑ k, P.piA a k = 1) (z : Bool) :
    P.V a z = P.meanA a z * (1 - P.meanA a z) := by
  unfold Platform.V
  have : ∑ k, P.piA a k * (P.p z k * (1 - P.meanA a z) ^ 2 + (1 - P.p z k) * P.meanA a z ^ 2) =
      (1 - P.meanA a z) ^ 2 * (∑ k, P.piA a k * P.p z k) + P.meanA a z ^ 2 * (∑ k, P.piA a k) -
        P.meanA a z ^ 2 * (∑ k, P.piA a k * P.p z k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [this, hs]
  unfold Platform.meanA
  ring
end P32p
open InterferenceDecision P32p
theorem solution {K : ℕ} (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (ν₁ : Fin (K + 1) → ℝ) (hν₁ : IsProbVec ν₁) :
    ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => (N : ℝ) * ExpVar ω) (1 / a * P.V a true + 1 / (1 - a) * P.V a false) := by
  have hw0 := expWeight_nonneg P hP a ha0 ha1 ν₁ hν₁
  have hsum := (piA_spec P hP a ha0 ha1).2
  set m1 := P.meanA a true
  set m0 := P.meanA a false
  have sum_phi : ∀ f : St K → ℝ, ∑ s, phi P a s * f s =
      ∑ k, P.piA a k * ∑ z : Bool, ∑ y : Bool, bernPmf a z * bernPmf (P.p z k) y * f (k, z, y) := by
    intro f
    simp only [phi, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun y _ => ?_
    ring
  have hu : ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => (∑ i, zr (ω.2.1 i) * zr (ω.2.2 i)) / N) (a * m1) := by
    have h := lln_exp P hP a ha0 ha1 ν₁ hν₁ (fun s => zr s.2.1 * zr s.2.2)
    convert h using 1
    rw [sum_phi]
    have hk : ∀ k, ∑ z : Bool, ∑ y : Bool, bernPmf a z * bernPmf (P.p z k) y *
        (zr (k, z, y).2.1 * zr (k, z, y).2.2) = a * P.p true k := by
      intro k
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [bernPmf, zr, if_true, Bool.false_eq_true, if_false]
      ring
    simp only [hk, m1, Platform.meanA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hz : ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => (∑ i, zr (ω.2.1 i)) / N) a := by
    have h := lln_exp P hP a ha0 ha1 ν₁ hν₁ (fun s => zr s.2.1)
    convert h using 1
    rw [sum_phi]
    have hk : ∀ k, ∑ z : Bool, ∑ y : Bool, bernPmf a z * bernPmf (P.p z k) y *
        zr (k, z, y).2.1 = a := by
      intro k
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [bernPmf, zr, if_true, Bool.false_eq_true, if_false]
      ring
    simp only [hk]
    rw [← Finset.sum_mul, hsum, one_mul]
  have hb : ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => (∑ i, (1 - zr (ω.2.1 i)) * zr (ω.2.2 i)) / N) ((1 - a) * m0) := by
    have h := lln_exp P hP a ha0 ha1 ν₁ hν₁ (fun s => (1 - zr s.2.1) * zr s.2.2)
    convert h using 1
    rw [sum_phi]
    have hk : ∀ k, ∑ z : Bool, ∑ y : Bool, bernPmf a z * bernPmf (P.p z k) y *
        ((1 - zr (k, z, y).2.1) * zr (k, z, y).2.2) = (1 - a) * P.p false k := by
      intro k
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [bernPmf, zr, if_true, Bool.false_eq_true, if_false]
      ring
    simp only [hk, m0, Platform.meanA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have he : ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N _ => 1 / (N : ℝ)) 0 :=
    convInProb_const _ _ _ tendsto_one_div_atTop_nhds_zero_nat
  have ha' : a ≠ 0 := ha0.ne'
  have ha'' : 1 - a ≠ 0 := by linarith
  have hr1 := cp2 _ hw0 _ _ _ _ (fun x y => x / y - (x / y) ^ 2)
    ((continuousAt_fst.div continuousAt_snd ha').sub
      ((continuousAt_fst.div continuousAt_snd ha').pow 2)) hu hz (m1 - m1 ^ 2)
    (by field_simp)
  have hd1 := cp2 _ hw0 _ _ _ _ (fun x y => x - y) (by fun_prop) hz he a (by simp)
  have ht1 := cp2 _ hw0 _ _ _ _ (fun x y => x / y) (continuousAt_fst.div continuousAt_snd ha')
    hr1 hd1 ((m1 - m1 ^ 2) / a) rfl
  have hr0 := cp2 _ hw0 _ _ _ _ (fun x y => x / (1 - y) - (x / (1 - y)) ^ 2)
    ((continuousAt_fst.div (continuousAt_const.sub continuousAt_snd) ha'').sub
      ((continuousAt_fst.div (continuousAt_const.sub continuousAt_snd) ha'').pow 2)) hb hz
    (m0 - m0 ^ 2) (by field_simp)
  have hd0 := cp2 _ hw0 _ _ _ _ (fun x y => (1 - x) - y) (by fun_prop) hz he (1 - a) (by simp)
  have ht0 := cp2 _ hw0 _ _ _ _ (fun x y => x / y) (continuousAt_fst.div continuousAt_snd ha'')
    hr0 hd0 ((m0 - m0 ^ 2) / (1 - a)) rfl
  have htot := cp2 _ hw0 _ _ _ _ (fun x y => x + y) (by fun_prop) ht1 ht0
    (1 / a * P.V a true + 1 / (1 - a) * P.V a false)
    (by rw [V_eq P a hsum, V_eq P a hsum]; field_simp; ring)
  refine convInProb_ev _ _ _ _ htot ?_
  filter_upwards [eventually_gt_atTop 0] with N hN ω
  rw [ExpVar, nvar_eq hN]
  rfl
