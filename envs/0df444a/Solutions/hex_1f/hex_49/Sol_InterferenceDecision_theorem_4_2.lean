-- Prove2me | solution 1 for InterferenceDecision.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:52:28.073632+00:00
-- url     : https://prove2.me/submissions/c0ab72c5-a5d0-4d6f-a7af-5f5eafed92ff

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform
import Theorems.hex_a4.hex_1f.Thm_InterferenceDecision_t42_aa_clt
import Theorems.hex_98.hex_b8.Thm_InterferenceDecision_fmc_lln
import Theorems.hex_c9.hex_a6.Thm_InterferenceDecision_fpp_limit
import Theorems.hex_7f.hex_50.Thm_InterferenceDecision_proposition_3_1
import Theorems.hex_58.hex_42.Thm_InterferenceDecision_bd_ctmcStationary_spec
import Theorems.hex_7b.hex_cc.Thm_InterferenceDecision_bd_pasta
import Theorems.hex_9d.hex_61.Thm_InterferenceDecision_bd_path_marginal

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace T42q
open InterferenceDecision

variable {K : ℕ} (P : Platform K)

lemma tau_nonneg (hP : P.Valid) (k : Fin (K + 1)) : 0 ≤ P.tau k := by
  obtain ⟨_, _, _, _, h0, _, hm⟩ := hP
  rw [← h0]; exact hm (Fin.zero_le k)

lemma tau_pos (hP : P.Valid) (k : Fin (K + 1)) (hk : k ≠ 0) : 0 < P.tau k := hP.2.2.2.2.2.1 k hk

lemma lam_pos (hP : P.Valid) : 0 < P.lam := hP.2.1

/-- per-state departure-before-arrival probability, indexed by naturals -/
noncomputable def rr (n : ℕ) : ℝ :=
  if h : n < K + 1 then P.tau ⟨n, h⟩ / (P.lam + P.tau ⟨n, h⟩) else 0

lemma prod_filter_eq (k' m : Fin (K + 1)) :
    ∏ κ ∈ univ.filter (fun κ : Fin (K + 1) => k' < κ ∧ κ ≤ m), P.tau κ / (P.lam + P.tau κ) =
      ∏ j ∈ Finset.Ico ((k' : ℕ) + 1) ((m : ℕ) + 1), rr P j := by
  refine Finset.prod_nbij' (fun κ => (κ : ℕ)) (fun n => ⟨min n K, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    rw [Finset.mem_filter, Fin.lt_def, Fin.le_def] at hκ
    rw [Finset.mem_Ico]; omega
  · intro n hn
    have := m.isLt
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_filter, Fin.lt_def, Fin.le_def]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> simp only [Fin.val_mk] <;> omega
  · intro κ _
    apply Fin.ext; simp only [Fin.val_mk]; have := κ.isLt; omega
  · intro n hn
    have := m.isLt
    rw [Finset.mem_Ico] at hn
    simp only [Fin.val_mk]; omega
  · intro κ _
    simp only [rr, κ.isLt, dite_true]

lemma interKernel_eq (hP : P.Valid) (m k' : Fin (K + 1)) :
    P.interKernel m k' = if (k' : ℕ) ≤ m then
      (∏ j ∈ Finset.Ico ((k' : ℕ) + 1) ((m : ℕ) + 1), rr P j) * (1 - rr P k') else 0 := by
  unfold Platform.interKernel
  rw [prod_filter_eq]
  have hl := lam_pos P hP
  have ht := tau_nonneg P hP k'
  by_cases h : k' ≤ m
  · rw [if_pos h, if_pos (Fin.le_def.1 h)]
    congr 1
    simp only [rr, k'.isLt, dite_true]
    field_simp; ring
  · rw [if_neg h, if_neg (by rw [Fin.le_def] at h; exact h)]

lemma rr_zero (hP : P.Valid) : rr P 0 = 0 := by
  simp [rr, hP.2.2.2.2.1]

lemma interKernel_row (hP : P.Valid) (m : Fin (K + 1)) : ∑ k', P.interKernel m k' = 1 := by
  simp_rw [interKernel_eq P hP]
  set F : ℕ → ℝ := fun n => if n ≤ m then
    (∏ j ∈ Finset.Ico (n + 1) ((m : ℕ) + 1), rr P j) * (1 - rr P n) else 0 with hF
  have h1 : ∑ k' : Fin (K + 1), F k' = ∑ n ∈ range (K + 1), F n := Fin.sum_univ_eq_sum_range F _
  rw [show (∑ k' : Fin (K + 1), (if (k' : ℕ) ≤ m then
      (∏ j ∈ Finset.Ico ((k' : ℕ) + 1) ((m : ℕ) + 1), rr P j) * (1 - rr P k') else 0)) =
      ∑ k' : Fin (K + 1), F k' from rfl, h1]
  have hm := m.isLt
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show (m : ℕ) + 1 ≤ K + 1 by omega))
    (fun n _ hn => by simp only [Finset.mem_range] at hn; simp only [hF]; rw [if_neg (by omega)])]
  set T : ℕ → ℝ := fun n => ∏ j ∈ Finset.Ico n ((m : ℕ) + 1), rr P j with hT
  have hFT : ∀ n ∈ range ((m : ℕ) + 1), F n = T (n + 1) - T n := by
    intro n hn
    simp only [Finset.mem_range] at hn
    simp only [hF, hT]
    rw [if_pos (by omega), Finset.prod_eq_prod_Ico_succ_bot (show n < (m : ℕ) + 1 by omega)]
    ring
  rw [Finset.sum_congr rfl hFT, Finset.sum_range_sub]
  simp only [hT]
  rw [Finset.Ico_self, Finset.prod_empty,
    Finset.prod_eq_prod_Ico_succ_bot (show 0 < (m : ℕ) + 1 by omega), rr_zero P hP]
  ring

lemma interKernel_nonneg (hP : P.Valid) (m k' : Fin (K + 1)) : 0 ≤ P.interKernel m k' := by
  unfold Platform.interKernel
  have hl := lam_pos P hP
  split_ifs
  · refine mul_nonneg (Finset.prod_nonneg fun κ _ => ?_) ?_
    · have := tau_nonneg P hP κ; positivity
    · have := tau_nonneg P hP k'; positivity
  · exact le_refl _

lemma interKernel_zero_pos (hP : P.Valid) (m : Fin (K + 1)) : 0 < P.interKernel m 0 := by
  unfold Platform.interKernel
  have hl := lam_pos P hP
  rw [if_pos (Fin.zero_le m)]
  refine mul_pos (Finset.prod_pos fun κ hκ => ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    have := tau_pos P hP κ (ne_of_gt hκ.1)
    positivity
  · have := tau_nonneg P hP 0; positivity

lemma p0_nonneg (hP : P.Valid) (k : Fin (K + 1)) : 0 ≤ P.p0 k := by
  obtain ⟨_, _, ⟨hA, hL, _⟩, _⟩ := hP
  rw [← hL]; exact hA.antitone (Fin.le_last k)

lemma p0_le_one (hP : P.Valid) (k : Fin (K + 1)) : P.p0 k ≤ 1 := hP.2.2.1.2.2 k

lemma p0_pos (hP : P.Valid) (k : Fin (K + 1)) (hk : (k : ℕ) < K) : 0 < P.p0 k := by
  obtain ⟨_, _, ⟨hA, hL, _⟩, _⟩ := hP
  rw [← hL]; exact hA (Fin.lt_def.2 (by simpa using hk))

/-! ## The arrival chain under global control -/

abbrev AS (K : ℕ) := Fin (K + 1) × Bool

noncomputable def Tm : Matrix (AS K) (AS K) ℝ :=
  fun x x' => P.interKernel (Platform.postState x.1 x.2) x'.1 * bernPmf (P.p0 x'.1) x'.2

lemma bern_nonneg' (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (b : Bool) : 0 ≤ bernPmf r b := by
  cases b <;> simp [bernPmf] <;> linarith

lemma Tm_stoch (hP : P.Valid) : IsStochastic (Tm P) := by
  refine ⟨fun x x' => mul_nonneg (interKernel_nonneg P hP _ _)
    (bern_nonneg' _ (p0_nonneg P hP _) (p0_le_one P hP _) _), fun x => ?_⟩
  simp only [Tm, Fintype.sum_prod_type, Fintype.sum_bool, bernPmf, if_true, Bool.false_eq_true,
    if_false]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans
    (interKernel_row P hP (Platform.postState x.1 x.2))
  ring

lemma Tm_doeblin (hP : P.Valid) : ∃ δ : ℝ, 0 < δ ∧ ∀ s, δ ≤ Tm P s (0, true) := by
  obtain ⟨s₁, -, hs₁⟩ := Finset.exists_min_image (Finset.univ : Finset (AS K))
    (fun s => Tm P s (0, true)) Finset.univ_nonempty
  refine ⟨Tm P s₁ (0, true), ?_, fun s => hs₁ s (Finset.mem_univ _)⟩
  simp only [Tm, bernPmf, if_true]
  exact mul_pos (interKernel_zero_pos P hP _) (p0_pos P hP 0 (by simp; exact hP.1))

lemma bookStep_split (π q : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    Platform.bookStep π q m = π m * (1 - q m) + (if m = 0 then 0 else π (m - 1) * q (m - 1)) := by
  unfold Platform.bookStep
  split_ifs with h
  · subst h; ring
  · rfl

lemma post_sum (π q : Fin (K + 1) → ℝ) (hqK : q (Fin.last K) = 0) (g : Fin (K + 1) → ℝ) :
    ∑ k, ∑ y, π k * bernPmf (q k) y * g (Platform.postState k y) =
      ∑ m, Platform.bookStep π q m * g m := by
  simp only [Fintype.sum_bool, bernPmf, Platform.postState, if_true, Bool.false_eq_true, if_false]
  simp_rw [bookStep_split, add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [hqK, mul_zero, zero_mul, add_zero, if_pos, zero_add]
  simp only [Fin.succ_ne_zero, if_false]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (j.succ - 1 : Fin (K + 1)) = j.castSucc := by
    ext; rw [Fin.coe_sub_one]; simp
  have e2 : (⟨min ((j.castSucc : Fin (K + 1)) + 1 : ℕ) K, by omega⟩ : Fin (K + 1)) = j.succ := by
    ext; simp
  rw [e1, e2]

lemma p_false : P.p false = P.p0 := rfl

lemma phi_stationary (hP : P.Valid) :
    IsStationaryDist (Tm P) (fun x => P.piZ false x.1 * bernPmf (P.p0 x.1) x.2) := by
  have hspec := bd_ctmcStationary_spec (fun k => P.lam * P.p false k) P.tau
    (fun k hk => mul_pos (lam_pos P hP) (p0_pos P hP k hk)) (fun k hk => tau_pos P hP k hk)
  obtain ⟨hpos, hsum, -⟩ := hspec
  refine ⟨fun x => mul_nonneg (hpos x.1).le
    (bern_nonneg' _ (p0_nonneg P hP _) (p0_le_one P hP _) _), ?_, fun x' => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, bernPmf, if_true, Bool.false_eq_true, if_false]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans hsum
    unfold Platform.piZ; ring
  · have hpasta := bd_pasta P hP P.p0 (fun k hk => p0_pos P hP k hk) hP.2.2.1.2.1 x'.1
    have hps := post_sum (P.piZ false) P.p0 hP.2.2.1.2.1 (fun m => P.interKernel m x'.1)
    rw [Fintype.sum_prod_type]
    simp only [Tm]
    have : ∀ k y, P.piZ false k * bernPmf (P.p0 k) y *
        (P.interKernel (Platform.postState k y) x'.1 * bernPmf (P.p0 x'.1) x'.2) =
        bernPmf (P.p0 x'.1) x'.2 * (P.piZ false k * bernPmf (P.p0 k) y *
          P.interKernel (Platform.postState k y) x'.1) := fun k y => by ring
    simp_rw [this, ← Finset.mul_sum]
    rw [hps]
    unfold Platform.piZ at hpasta ⊢
    rw [p_false, hpasta]; ring

/-- the arrival-chain path weight coincides with `pathWeight` under global control -/
lemma pw_eq (hP : P.Valid) (ν : Fin (K + 1) → ℝ) {N : ℕ} (s : Fin N → AS K) :
    (if h : 0 < N then ν (s ⟨0, h⟩).1 * bernPmf (P.p0 (s ⟨0, h⟩).1) (s ⟨0, h⟩).2 else 1) *
      ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then Tm P (s i) (s ⟨i + 1, h⟩) else 1) =
    P.pathWeight ν (fun _ => false) (fun i => (s i).1) (fun i => (s i).2) := by
  unfold Platform.pathWeight
  beta_reduce
  rw [p_false]
  rcases N with _ | n
  · simp
  · simp only [dif_pos (Nat.succ_pos n)]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (f := fun i : Fin (n + 1) =>
      if h : (i : ℕ) + 1 < n + 1 then P.interKernel (Platform.postState (s i).1 (s i).2)
        (s ⟨i + 1, h⟩).1 else 1), Fin.prod_univ_succ (f := fun i : Fin (n + 1) =>
          bernPmf (P.p0 (s i).1) (s i).2)]
    simp only [Fin.val_last, lt_self_iff_false, dif_neg, not_false_eq_true, mul_one,
      Fin.coe_castSucc]
    have hj : ∀ j : Fin n, (j : ℕ) + 1 < n + 1 := fun j => by omega
    simp only [hj, dif_pos]
    have e : ∀ j : Fin n, (⟨(j : ℕ) + 1, hj j⟩ : Fin (n + 1)) = j.succ := fun j => rfl
    simp only [e, Tm, Finset.prod_mul_distrib]
    have e0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
    rw [e0]
    ring

/-! ## Transport along equivalences -/

section transport
variable {Ω Ω' : ℕ → Type*} [∀ N, Fintype (Ω N)] [∀ N, Fintype (Ω' N)]

lemma inLaw_transport (e : ∀ N, Ω N ≃ Ω' N) (w f : ∀ N, Ω' N → ℝ) (w2 f2 : ∀ N, Ω N → ℝ)
    (hw : ∀ N ω, w2 N ω = w N (e N ω)) (hf : ∀ N ω, f2 N ω = f N (e N ω)) (μ : Measure ℝ)
    (h : ConvInLaw w f μ) : ConvInLaw w2 f2 μ := by
  intro g
  refine (h g).congr' (Eventually.of_forall fun N => ?_)
  rw [← Equiv.sum_comp (e N)]
  simp only [hw, hf]

lemma probOf_transport (e : ∀ N, Ω N ≃ Ω' N) (w : ∀ N, Ω' N → ℝ) (w2 : ∀ N, Ω N → ℝ)
    (hw : ∀ N ω, w2 N ω = w N (e N ω)) (N : ℕ) (E : Ω' N → Prop) :
    probOf (w2 N) (fun ω => E (e N ω)) = probOf (w N) E := by
  unfold probOf
  rw [← Equiv.sum_comp (e N)]
  simp only [hw]

lemma inProb_transport (e : ∀ N, Ω N ≃ Ω' N) (w f : ∀ N, Ω' N → ℝ) (w2 f2 : ∀ N, Ω N → ℝ)
    (hw : ∀ N ω, w2 N ω = w N (e N ω)) (hf : ∀ N ω, f2 N ω = f N (e N ω)) (c : ℝ)
    (h : ConvInProb w f c) : ConvInProb w2 f2 c := by
  intro ε hε
  refine (h ε hε).congr' (Eventually.of_forall fun N => ?_)
  rw [← probOf_transport e w w2 hw N]
  simp only [hf]

end transport

/-! ## Observations of the platform under global control -/

abbrev GG (K N : ℕ) := (Fin N → Fin (K + 1)) × (Fin N → Bool)

def eS (K N : ℕ) : (Fin N → AS K) ≃ GG K N where
  toFun s := (fun i => (s i).1, fun i => (s i).2)
  invFun γ := fun i => (γ.1 i, γ.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def WW (ν : Fin (K + 1) → ℝ) (N : ℕ) (γ : GG K N) : ℝ :=
  P.pathWeight ν (fun _ => false) γ.1 γ.2

/-- the stationary booking probability `ρ₀ = ∑ π₀(k) p₀(k)` -/
noncomputable def mm : ℝ := ∑ k, P.piZ false k * P.p0 k

lemma WW_eq (hP : P.Valid) (ν : Fin (K + 1) → ℝ) (N : ℕ) (s : Fin N → AS K) :
    (if h : 0 < N then ν (s ⟨0, h⟩).1 * bernPmf (P.p0 (s ⟨0, h⟩).1) (s ⟨0, h⟩).2 else 1) *
      ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then Tm P (s i) (s ⟨i + 1, h⟩) else 1) =
    WW P ν N (eS K N s) := pw_eq P hP ν s

lemma lln (hP : P.Valid) (ν : Fin (K + 1) → ℝ) (hν : IsProbVec ν) :
    ConvInProb (WW P ν) (fun N γ => (∑ i, zr (γ.2 i)) / N) (mm P) := by
  obtain ⟨δ, hδ, hD⟩ := Tm_doeblin P hP
  have hμ : IsProbVec (fun x : AS K => ν x.1 * bernPmf (P.p0 x.1) x.2) := by
    refine ⟨fun x => mul_nonneg (hν.1 _) (bern_nonneg' _ (p0_nonneg P hP _) (p0_le_one P hP _) _),
      ?_⟩
    rw [Fintype.sum_prod_type, ← hν.2]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Fintype.sum_bool, bernPmf]; ring
  have h := fmc_lln (Tm P) (Tm_stoch P hP) (0, true) δ hδ hD _ (phi_stationary P hP) _ hμ
    (fun x => zr x.2)
  have hval : ∑ x : AS K, P.piZ false x.1 * bernPmf (P.p0 x.1) x.2 * zr x.2 = mm P := by
    rw [Fintype.sum_prod_type]; unfold mm
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Fintype.sum_bool, bernPmf, zr]
  rw [hval] at h
  intro ε hε
  refine (h ε hε).congr' (Eventually.of_forall fun N => ?_)
  rw [← probOf_transport (fun N => (eS K N).symm) (fun N s => (if h : 0 < N then ν (s ⟨0, h⟩).1 *
      bernPmf (P.p0 (s ⟨0, h⟩).1) (s ⟨0, h⟩).2 else 1) *
      ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then Tm P (s i) (s ⟨i + 1, h⟩) else 1))
      (WW P ν) (fun N γ => by rw [WW_eq P hP ν N]; rfl) N]
  rfl

lemma WW_nonneg (hP : P.Valid) (ν : Fin (K + 1) → ℝ) (hν : IsProbVec ν) (N : ℕ) (γ : GG K N) :
    0 ≤ WW P ν N γ := by
  have := WW_eq P hP ν N ((eS K N).symm γ)
  rw [Equiv.apply_symm_apply] at this
  rw [← this]
  refine mul_nonneg ?_ (Finset.prod_nonneg fun i _ => ?_)
  · split_ifs
    · exact mul_nonneg (hν.1 _) (bern_nonneg' _ (p0_nonneg P hP _) (p0_le_one P hP _) _)
    · exact zero_le_one
  · split_ifs
    · exact (Tm_stoch P hP).1 _ _
    · exact zero_le_one

lemma WW_sum (hP : P.Valid) (ν : Fin (K + 1) → ℝ) (hν : IsProbVec ν) (N : ℕ) :
    ∑ γ, WW P ν N γ = 1 := by
  rw [Fintype.sum_prod_type]
  exact (bd_path_marginal P hP ν hν (fun _ : Fin N => false)).1

/-! ## The experiment under `p₁ = p₀` -/

def eE (K N : ℕ) : Platform.ExpOutcome K N ≃ (Fin N → Bool) × GG K N where
  toFun ω := (ω.2.1, (ω.1, ω.2.2))
  invFun q := (q.2.1, q.1, q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma hpz (h31 : ∀ k, P.p1 k = P.p0 k) (z : Bool) : P.p z = P.p false := by
  cases z
  · rfl
  · funext k; simp [Platform.p, h31]

lemma expW_eq (h31 : ∀ k, P.p1 k = P.p0 k) (a : ℝ) (ν : Fin (K + 1) → ℝ) (N : ℕ)
    (ω : Platform.ExpOutcome K N) :
    P.expWeight a ν N ω = bernWeight a (eE K N ω).1 * WW P ν N (eE K N ω).2 := by
  unfold Platform.expWeight WW Platform.pathWeight
  simp only [hpz P h31]
  rfl

lemma bernWeight_sum (a : ℝ) (N : ℕ) : ∑ Z : Fin N → Bool, bernWeight a Z = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => bernPmf a b)]
  simp [bernPmf]

lemma bernWeight_nonneg' (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (N : ℕ) (Z : Fin N → Bool) :
    0 ≤ bernWeight a Z :=
  Finset.prod_nonneg fun i _ => bern_nonneg' a ha0 ha1 _

lemma stat_spec (hP : P.Valid) :
    (∀ k, 0 < P.piZ false k) ∧ ∑ k, P.piZ false k = 1 := by
  have h := bd_ctmcStationary_spec (fun k => P.lam * P.p false k) P.tau
    (fun k hk => mul_pos (lam_pos P hP) (p0_pos P hP k hk)) (fun k hk => tau_pos P hP k hk)
  exact ⟨h.1, h.2.1⟩

lemma mm_pos (hP : P.Valid) : 0 < mm P := by
  obtain ⟨h1, _⟩ := stat_spec P hP
  have hK : (0 : ℕ) < K := hP.1
  calc 0 < P.piZ false 0 * P.p0 0 := mul_pos (h1 0) (p0_pos P hP 0 (by simpa using hK))
    _ ≤ mm P := by
      unfold mm
      exact Finset.single_le_sum (f := fun k => P.piZ false k * P.p0 k)
        (fun k _ => mul_nonneg (h1 k).le (p0_nonneg P hP k)) (Finset.mem_univ 0)

lemma mm_lt_one (hP : P.Valid) : mm P < 1 := by
  obtain ⟨h1, h2⟩ := stat_spec P hP
  have hlast : P.p0 (Fin.last K) = 0 := hP.2.2.1.2.1
  have : 0 < ∑ k, P.piZ false k * (1 - P.p0 k) := by
    calc 0 < P.piZ false (Fin.last K) * (1 - P.p0 (Fin.last K)) := by
          rw [hlast]; simpa using h1 _
      _ ≤ _ := Finset.single_le_sum (f := fun k => P.piZ false k * (1 - P.p0 k))
          (fun k _ => mul_nonneg (h1 k).le (by linarith [p0_le_one P hP k])) (Finset.mem_univ _)
  have e : ∑ k, P.piZ false k * (1 - P.p0 k) = 1 - mm P := by
    unfold mm; simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h2]
  linarith

lemma piA_eq (h31 : ∀ k, P.p1 k = P.p0 k) (a : ℝ) : P.piA a = P.piZ false := by
  unfold Platform.piA Platform.piZ
  congr 1
  funext k
  simp only [Platform.qa, Platform.p, h31, Bool.false_eq_true, if_false]
  ring

lemma V_eq (hP : P.Valid) (h31 : ∀ k, P.p1 k = P.p0 k) (a : ℝ) :
    P.V a false = mm P * (1 - mm P) := by
  obtain ⟨_, h2⟩ := stat_spec P hP
  have hm : P.meanA a false = mm P := by
    unfold Platform.meanA mm; rw [piA_eq P h31]; rfl
  unfold Platform.V
  rw [hm, piA_eq P h31]
  have e : ∀ k, P.piZ false k * (P.p false k * (1 - mm P) ^ 2 + (1 - P.p false k) * mm P ^ 2) =
      P.piZ false k * P.p0 k * ((1 - mm P) ^ 2 - mm P ^ 2) + P.piZ false k * mm P ^ 2 := by
    intro k; simp only [p_false]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, h2]
  unfold mm; ring

lemma V_tf (h31 : ∀ k, P.p1 k = P.p0 k) (a : ℝ) : P.V a false = P.V a true := by
  unfold Platform.V Platform.meanA
  rw [hpz P h31 true]

end T42q

open InterferenceDecision in
theorem solution {K : ℕ} (P : Platform K) (hP : P.Valid) (a α : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (ν₁ : Fin (K + 1) → ℝ) (hν₁ : IsProbVec ν₁)
    (hSC : P.SignConsistent) (hH0 : P.GTE = 0) :
    P.V a false = P.V a true ∧
    ConvInLaw (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => Real.sqrt N * ExpGTE ω)
      (gaussianReal 0 ((1 / a + 1 / (1 - a)) * P.V a false).toNNReal) ∧
    ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => (N : ℝ) * ExpVar ω) ((1 / a + 1 / (1 - a)) * P.V a false) ∧
    ConvInLaw (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun _ ω => ExpT ω) (gaussianReal 0 1) ∧
    Tendsto (fun N => P.FPP a α ν₁ N) atTop (𝓝 α) := by
  have h31 := proposition_3_1 P hP hSC hH0
  have hm := T42q.lln P hP ν₁ hν₁
  have hs : ConvInProb (T42q.WW P ν₁) (fun N γ => (∑ i, zr (γ.2 i) ^ 2) / N) (T42q.mm P) := by
    have e : ∀ b : Bool, zr b ^ 2 = zr b := by intro b; cases b <;> simp [zr]
    simpa only [e] using hm
  have hc := t42_aa_clt (Γ := T42q.GG K) (T42q.WW P ν₁) (T42q.WW_nonneg P hP ν₁ hν₁)
    (T42q.WW_sum P hP ν₁ hν₁) (fun N γ i => zr (γ.2 i)) 1
    (by intro N γ i; cases γ.2 i <;> simp [zr]) (T42q.mm P) (T42q.mm P) hm hs a ha0 ha1
  have hV : (1 / a + 1 / (1 - a)) * P.V a false =
      (T42q.mm P - T42q.mm P ^ 2) / (a * (1 - a)) := by
    rw [T42q.V_eq P hP h31]
    have : 1 - a ≠ 0 := by linarith
    field_simp; ring
  have hw : ∀ N ω, P.expWeight a ν₁ N ω =
      bernWeight a (T42q.eE K N ω).1 * T42q.WW P ν₁ N (T42q.eE K N ω).2 :=
    T42q.expW_eq P h31 a ν₁
  have hT : ConvInLaw (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun _ ω => ExpT ω) (gaussianReal 0 1) :=
    T42q.inLaw_transport (T42q.eE K) (fun N ω => bernWeight a ω.1 * T42q.WW P ν₁ N ω.2)
      (fun N ω => tStat ω.1 (fun i => zr (ω.2.2 i))) (fun N => P.expWeight a ν₁ N)
      (fun _ ω => ExpT ω) hw (fun _ _ => rfl) _
      (hc.2.2 (by nlinarith [T42q.mm_pos P hP, T42q.mm_lt_one P hP]))
  have hw0 : ∀ N ω, 0 ≤ P.expWeight a ν₁ N ω := fun N ω => by
    rw [hw]
    exact mul_nonneg (T42q.bernWeight_nonneg' a ha0.le ha1.le N _)
      (T42q.WW_nonneg P hP ν₁ hν₁ N _)
  have hw1 : ∀ N, ∑ ω, P.expWeight a ν₁ N ω = 1 := fun N => by
    rw [← Equiv.sum_comp (T42q.eE K N).symm]
    simp only [hw, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, T42q.WW_sum P hP ν₁ hν₁, mul_one]
    exact T42q.bernWeight_sum a N
  refine ⟨T42q.V_tf P h31 a, ?_, ?_, hT, ?_⟩
  · rw [hV]
    exact T42q.inLaw_transport (T42q.eE K) (fun N ω => bernWeight a ω.1 * T42q.WW P ν₁ N ω.2)
      (fun N ω => Real.sqrt N * gteHat ω.1 (fun i => zr (ω.2.2 i)))
      (fun N => P.expWeight a ν₁ N) (fun N ω => Real.sqrt N * ExpGTE ω) hw (fun _ _ => rfl) _ hc.1
  · rw [hV]
    exact T42q.inProb_transport (T42q.eE K) (fun N ω => bernWeight a ω.1 * T42q.WW P ν₁ N ω.2)
      (fun N ω => (N : ℝ) * varHat ω.1 (fun i => zr (ω.2.2 i)))
      (fun N => P.expWeight a ν₁ N) (fun N ω => (N : ℝ) * ExpVar ω) hw (fun _ _ => rfl) _ hc.2.1
  · exact fpp_limit (fun N => P.expWeight a ν₁ N) (fun _ ω => ExpT ω) hw0 hw1 hT α hα0 hα1
