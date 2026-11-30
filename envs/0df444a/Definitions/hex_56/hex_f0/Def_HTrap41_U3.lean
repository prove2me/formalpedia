-- Prove2me | Definitions.hex_56.hex_f0.Def_HTrap41_U3
-- name    : HTrap41_U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:21:30.462131+00:00
-- url     : https://prove2.me/theorems/56f025a9-cb34-5042-b160-54661d9468a1
-- title:
--   Gradient-only trapping for Theorem 4.1: correctness analysis
-- statement:
--   Library unit 3 of the proof of Theorem 4.1. It proves the correctness of the trapping algorithm: separator grid edges are short, the separator model approximates $f-f(x_t)$ within $\\epsilon_0/4$ once every edge increment is estimated within its tolerance, the buffered pivot update preserves the trapping invariant (positivity of $f(y)-f(x_t)+\\varepsilon_t\\|y-x_t\\|$ on certified faces), the terminal model certifies $\\varepsilon$-stationarity (or $\\|G_\\gamma\\|\\le\\varepsilon$ on the cube), the deterministic quadrature is always accurate, and in the randomized version all but a $\\rho$ fraction of the seeds are good (union bound over rounds and edges).
-- source:
--   Zhou–Sugiyama–Suzuki, Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms and First-Order Lower Bounds, arXiv:2610.02791, Section 4 (Theorem 4.1, Algorithms 1–2, Lemma 4.2) and Appendix A

import Definitions.hex_20.hex_75.Def_HTrap41_U1
namespace HT
open Finset
namespace Par
variable {P : Par} {Ω : Type}
def EdgeAcc (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P) (A : P.QI t → E P.d)
    (ht : t < P.T) (f : E P.d → ℝ) : Prop :=
  ∀ (ℓ : Fin (P.J t + 1)) (q : Fin 2) (k : Fin P.d' → Fin ((P.m + 1) * 2 ^ (ℓ : ℕ) + 1)),
    |P.est sampler t ω s A ht ℓ q k -
      (f (P.pos s t ℓ q (fun j => k j)) - f (P.par s t ℓ q (fun j => k j)))| ≤ P.xi t
theorem algmodel_norm_le {n : ℕ} (v : E n) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) :
    ‖v‖ ≤ Real.sqrt (n : ℝ) * c := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i, ‖v i‖ ^ 2 ≤ (n : ℝ) * c ^ 2 := by
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin n, c ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = (n : ℝ) * c ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ Real.sqrt ((n : ℝ) * c ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (n : ℝ) * c := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hc]
theorem algmodel_pos_same (s : St P) (t ℓ : ℕ) (q : Fin 2) (k : Fin P.d' → ℕ) :
    (P.pos s t ℓ q k) (P.jj t) = P.sepc s t q := by
  simp [Par.pos]
theorem algmodel_pos_succAbove (s : St P) (t ℓ : ℕ) (q : Fin 2) (k : Fin P.d' → ℕ) (i : Fin P.d') :
    (P.pos s t ℓ q k) ((P.jj t).succAbove i) = s.a ((P.jj t).succAbove i) + (k i : ℝ) *
      (s.b ((P.jj t).succAbove i) - s.a ((P.jj t).succAbove i)) / (((P.m : ℝ) + 1) * 2 ^ ℓ) := by
  simp [Par.pos]
theorem algmodel_sepc_mem (hV : P.Valid) (t : ℕ) (s : St P) (hs : P.WF t s) (q : Fin 2) :
    s.a (P.jj t) ≤ P.sepc s t q ∧ P.sepc s t q ≤ s.b (P.jj t) := by
  have hw := (sideL_pos hV t (P.jj t)).le
  rw [← hs.1 (P.jj t)] at hw
  have hq : (q : ℝ) ≤ 1 := by
    have := q.isLt; exact_mod_cast Nat.lt_succ_iff.mp this
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  unfold Par.sepc
  constructor <;> nlinarith
theorem algmodel_pos_mem (hV : P.Valid) (t : ℕ) (s : St P) (hs : P.WF t s) (q : Fin 2)
    (k : Fin P.d' → ℕ) (hk : ∀ i, k i ≤ (P.m + 1) * 2 ^ 0) :
    P.pos s t 0 q k ∈ boxS s.a s.b := by
  intro i
  rcases Fin.eq_self_or_eq_succAbove (P.jj t) i with rfl | ⟨i', rfl⟩
  · rw [algmodel_pos_same]; exact algmodel_sepc_mem hV t s hs q
  · rw [algmodel_pos_succAbove]
    have hw := (sideL_pos hV t ((P.jj t).succAbove i')).le
    rw [← hs.1 _] at hw
    have hki : (k i' : ℝ) ≤ (P.m : ℝ) + 1 := by
      have := hk i'; simp at this; exact_mod_cast this
    have hm : (0 : ℝ) < (P.m : ℝ) + 1 := by positivity
    simp only [pow_zero, mul_one]
    constructor
    · have : 0 ≤ (k i' : ℝ) * (s.b ((P.jj t).succAbove i') - s.a ((P.jj t).succAbove i')) /
          ((P.m : ℝ) + 1) := by positivity
      linarith
    · rw [← sub_nonneg]
      have : (k i' : ℝ) * (s.b ((P.jj t).succAbove i') - s.a ((P.jj t).succAbove i')) /
          ((P.m : ℝ) + 1) ≤ s.b ((P.jj t).succAbove i') - s.a ((P.jj t).succAbove i') := by
        rw [div_le_iff₀ hm]; nlinarith
      linarith
theorem edge_len (hV : P.Valid) (t : ℕ) (s : St P) (hs : P.WF t s) (ℓ : ℕ) (q : Fin 2)
    (k : Fin P.d' → ℕ) (hk : ∀ i, k i ≤ (P.m + 1) * 2 ^ ℓ) :
    ‖P.pos s t ℓ q k - P.par s t ℓ q k‖ ≤ P.lam t ℓ := by
  have hr := rr_pos hV t
  unfold Par.lam
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hpar : P.par s t 0 q k = s.x := by simp [Par.par]
    rw [hpar]
    have hp := algmodel_pos_mem hV t s hs q k hk
    have hx := hs.2.1
    rw [pow_zero, div_one]
    refine algmodel_norm_le _ _ hr.le fun i => ?_
    have h1 := hp i; have h2 := hx i
    have h3 : s.b i - s.a i ≤ P.rr t := by rw [hs.1 i]; exact sideL_le_rr hV t i
    simp only [PiLp.sub_apply]
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · obtain ⟨l, rfl⟩ : ∃ l, ℓ = l + 1 := ⟨ℓ - 1, by omega⟩
    have hpar : P.par s t (l + 1) q k = P.pos s t l q (fun i => k i / 2) := by
      simp [Par.par]
    rw [hpar, mul_div_assoc]
    refine algmodel_norm_le _ _ (by positivity) fun i => ?_
    simp only [PiLp.sub_apply]
    rcases Fin.eq_self_or_eq_succAbove (P.jj t) i with rfl | ⟨i', rfl⟩
    · rw [algmodel_pos_same, algmodel_pos_same, sub_self, abs_zero]; positivity
    · rw [algmodel_pos_succAbove, algmodel_pos_succAbove]
      set w := s.b ((P.jj t).succAbove i') - s.a ((P.jj t).succAbove i')
      have hw : 0 < w := by
        have := sideL_pos hV t ((P.jj t).succAbove i'); rw [← hs.1 _] at this; exact this
      have hwr : w ≤ P.rr t := by
        have := sideL_le_rr hV t ((P.jj t).succAbove i'); rw [← hs.1 _] at this; exact this
      have hdm : ((k i' : ℕ) : ℝ) = 2 * ((k i' / 2 : ℕ) : ℝ) + ((k i' % 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod (k i') 2).symm
      have hr2 : ((k i' % 2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt (k i') (by norm_num))
      have hm : (1 : ℝ) ≤ (P.m : ℝ) + 1 := by linarith [(Nat.cast_nonneg P.m : (0 : ℝ) ≤ P.m)]
      have heq : s.a ((P.jj t).succAbove i') + ((k i' : ℕ) : ℝ) * w / (((P.m : ℝ) + 1) * 2 ^ (l + 1)) -
          (s.a ((P.jj t).succAbove i') + ((k i' / 2 : ℕ) : ℝ) * w / (((P.m : ℝ) + 1) * 2 ^ l)) =
          ((k i' % 2 : ℕ) : ℝ) * w / (((P.m : ℝ) + 1) * 2 ^ (l + 1)) := by
        rw [hdm]; field_simp; ring
      rw [heq, abs_of_nonneg (by positivity)]
      have h2 : (0 : ℝ) < 2 ^ (l + 1) := by positivity
      rw [div_le_div_iff₀ (by positivity) h2]
      have h3 : ((k i' % 2 : ℕ) : ℝ) * w ≤ P.rr t := by
        calc ((k i' % 2 : ℕ) : ℝ) * w ≤ 1 * w := by gcongr
          _ ≤ P.rr t := by linarith
      calc ((k i' % 2 : ℕ) : ℝ) * w * 2 ^ (l + 1) ≤ P.rr t * 2 ^ (l + 1) := by gcongr
        _ ≤ P.rr t * (((P.m : ℝ) + 1) * 2 ^ (l + 1)) := by
          rw [← mul_assoc]; gcongr; nlinarith
theorem algmodel_tel (f : E P.d → ℝ) (t : ℕ) (s : St P) (q : Fin 2) (ℓ : ℕ) (k : Fin P.d' → ℕ) :
    ∀ n ≤ ℓ, ∑ l ∈ range (n + 1), (f (P.pos s t l q (fun i => k i / 2 ^ (ℓ - l))) -
      f (P.par s t l q (fun i => k i / 2 ^ (ℓ - l)))) =
      f (P.pos s t n q (fun i => k i / 2 ^ (ℓ - n))) - f s.x := by
  intro n
  induction n with
  | zero => intro _; simp [Par.par]
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ, ih (by omega)]
    have hpar : P.par s t (n + 1) q (fun i => k i / 2 ^ (ℓ - (n + 1))) =
        P.pos s t n q (fun i => k i / 2 ^ (ℓ - n)) := by
      simp only [Par.par, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      congr 1
      funext i
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      congr 2
      omega
    rw [hpar]; ring
theorem algmodel_val_err (f : E P.d → ℝ) (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ht : t < P.T)
    (ω : Ω) (s : St P) (A : P.QI t → E P.d) (hacc : P.EdgeAcc sampler t ω s A ht f)
    (ℓ : ℕ) (hℓ : ℓ ≤ P.J t) (q : Fin 2) (k : Fin P.d' → ℕ) (hk : ∀ i, k i ≤ (P.m + 1) * 2 ^ ℓ) :
    |P.val sampler t ω s A ht ℓ q k - (f (P.pos s t ℓ q k) - f s.x)| ≤ ((ℓ : ℝ) + 1) * P.xi t := by
  have e : (fun i => k i / 2 ^ (ℓ - ℓ)) = k := by funext i; simp
  have htel := algmodel_tel f t s q ℓ k ℓ le_rfl
  rw [e] at htel
  rw [← htel, Par.val, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ l ∈ range (ℓ + 1), P.xi t := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        have hl' : l < ℓ + 1 := Finset.mem_range.mp hl
        have hlJ : l < P.J t + 1 := by omega
        rw [dif_pos hlJ]
        have hmin : ∀ i, min (k i / 2 ^ (ℓ - l)) ((P.m + 1) * 2 ^ l) = k i / 2 ^ (ℓ - l) := by
          intro i
          refine min_eq_left (Nat.div_le_of_le_mul ?_)
          calc k i ≤ (P.m + 1) * 2 ^ ℓ := hk i
            _ = 2 ^ (ℓ - l) * ((P.m + 1) * 2 ^ l) := by
              rw [mul_left_comm, ← pow_add]; congr 2; omega
        have := hacc ⟨l, hlJ⟩ q (fun i => ⟨min (k i / 2 ^ (ℓ - l)) ((P.m + 1) * 2 ^ l),
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        simp only [hmin] at this ⊢
        exact this
    _ = ((ℓ : ℝ) + 1) * P.xi t := by simp
theorem algmodel_nu (P : Par) : (((P.m + 1 : ℕ) : ℝ) + P.β) = P.ν := by
  unfold Par.ν; push_cast; ring
theorem algmodel_Fhat (hV : P.Valid) (f : E P.d → ℝ) (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f)
    (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ht : t < P.T) (ω : Ω) (s : St P) (hs : P.WF t s)
    (A : P.QI t → E P.d) (hacc : P.EdgeAcc sampler t ω s A ht f) (q : Fin 2) (y : E P.d)
    (hyb : ∀ i, i ≠ P.jj t → s.a i ≤ y i ∧ y i ≤ s.b i) (hyj : y (P.jj t) = P.sepc s t q) :
    |P.Fhat sampler t ω s A ht q y - (f y - f s.x)| ≤ P.eps0 t / 4 := by
  obtain ⟨hβ0, hβ1, hL, _, _⟩ := valid_pos hV
  set j := P.jj t with hj
  set J := P.J t with hJ
  set c := P.sepc s t q with hc
  set w : Fin P.d' → ℝ := fun i => s.b (j.succAbove i) - s.a (j.succAbove i) with hw_def
  have hw : ∀ i, 0 < w i := fun i => by
    have := sideL_pos hV t (j.succAbove i); rw [← hs.1 _] at this; exact this
  have hwr : ∀ i, w i ≤ P.rr t := fun i => by
    have := sideL_le_rr hV t (j.succAbove i); rw [← hs.1 _] at this; exact this
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  set cw := P.cellw s t with hcw
  have hcw_eq : ∀ i, cw i = w i / 2 ^ J := fun i => rfl
  have hcwpos : ∀ i, 0 < cw i := fun i => by rw [hcw_eq]; exact div_pos (hw i) h2J
  have hcwW : ∀ i, cw i ≤ P.rr t / 2 ^ J := fun i => by
    rw [hcw_eq]; exact div_le_div_of_nonneg_right (hwr i) h2J.le
  set ci := P.cellIdx s t y with hci
  set z : Fin P.d' → ℝ := fun i => y (j.succAbove i) with hz_def
  set a' : Fin P.d' → ℝ := fun i => s.a (j.succAbove i) + (ci i : ℝ) * cw i with ha'
  have hci_le : ∀ i, ci i ≤ 2 ^ J - 1 := fun i => min_le_right _ _
  have hz : ∀ i, a' i ≤ z i ∧ z i ≤ a' i + cw i := by
    intro i
    have hzi : s.a (j.succAbove i) ≤ z i ∧ z i ≤ s.b (j.succAbove i) :=
      hyb _ (Fin.succAbove_ne j i)
    set u := (z i - s.a (j.succAbove i)) / cw i with hu
    have hcp := hcwpos i
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hcp.le
    have hzu : z i = s.a (j.succAbove i) + u * cw i := by rw [hu]; field_simp; ring
    have hcidef : ci i = min ⌊u⌋₊ (2 ^ J - 1) := rfl
    have hwcw : s.b (j.succAbove i) = s.a (j.succAbove i) + 2 ^ J * cw i := by
      rw [hcw_eq]; field_simp; simp [w]
    constructor
    · have h1 : (ci i : ℝ) ≤ u := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le hu0)
      show s.a (j.succAbove i) + (ci i : ℝ) * cw i ≤ z i
      rw [hzu]; nlinarith
    · show z i ≤ s.a (j.succAbove i) + (ci i : ℝ) * cw i + cw i
      rcases le_total ⌊u⌋₊ (2 ^ J - 1) with h | h
      · rw [hcidef, min_eq_left h]
        have := Nat.lt_floor_add_one u
        rw [hzu]; nlinarith
      · rw [hcidef, min_eq_right h, Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        calc z i ≤ s.b (j.succAbove i) := hzi.2
          _ = _ := by rw [hwcw]; ring
  set F : (Fin P.d' → ℝ) → ℝ := fun v => f (WithLp.toLp 2 (Fin.insertNth j c v)) - f s.x with hF_def
  set K : (Fin P.d' → Fin (P.m + 1 + 1)) → Fin P.d' → ℕ :=
    fun σ i => (P.m + 1) * ci i + (σ i : ℕ) with hK_def
  have hK : ∀ σ i, K σ i ≤ (P.m + 1) * 2 ^ J := by
    intro σ i
    have h1 := hci_le i
    have h2 := (σ i).isLt
    have h3 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    show (P.m + 1) * ci i + (σ i : ℕ) ≤ (P.m + 1) * 2 ^ J
    calc (P.m + 1) * ci i + (σ i : ℕ) ≤ (P.m + 1) * (2 ^ J - 1) + (P.m + 1) := by
          gcongr; omega
      _ = (P.m + 1) * 2 ^ J := by
          rw [← Nat.mul_succ]; congr 1; omega
  have hnode : ∀ σ, F (tnode (P.m + 1) a' cw σ) = f (P.pos s t J q (K σ)) - f s.x := by
    intro σ
    have hv : WithLp.toLp 2 (Fin.insertNth j c (tnode (P.m + 1) a' cw σ)) = P.pos s t J q (K σ) := by
      ext i
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
      · rw [algmodel_pos_same]; simp [hc]
      · rw [algmodel_pos_succAbove]
        simp only [Fin.insertNth_apply_succAbove, tnode, nd, ha', hcw_eq, hK_def,
          Nat.add_one_ne_zero, if_false, hw_def]
        push_cast
        field_simp
        ring
    simp only [hF_def]
    rw [hv]
  have hFz : F z = f y - f s.x := by
    simp only [hF_def]
    congr 2
    ext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
    · simp [hyj, hc]
    · simp [hz_def]
  have hdata : ∀ σ, |P.val sampler t ω s A ht J q (K σ) - F (tnode (P.m + 1) a' cw σ)| ≤ P.tau t := by
    intro σ
    rw [hnode]
    have := algmodel_val_err f sampler t ht ω s A hacc J le_rfl q (K σ) (hK σ)
    have hxi : ((J : ℝ) + 1) * P.xi t = P.tau t := by
      unfold Par.xi; rw [← hJ]; field_simp
    linarith
  have hFhat : P.Fhat sampler t ω s A ht q y =
      tmodel (P.m + 1) a' cw (fun σ => P.val sampler t ω s A ht J q (K σ)) z := rfl
  have hsplit := tmodel_sub (P.m + 1) a' cw (fun σ => P.val sampler t ω s A ht J q (K σ))
    (fun σ => F (tnode (P.m + 1) a' cw σ)) z
  have hstab := tmodel_stab (P.m + 1) a' cw hcwpos
    (fun σ => P.val sampler t ω s A ht J q (K σ) - F (tnode (P.m + 1) a' cw σ)) (P.tau t) hdata z hz
  have hlag : lagC (P.m + 1) ^ P.d' * P.tau t = P.eps0 t / 8 := by
    have := one_le_lagC (P.m + 1)
    have : 0 < lagC (P.m + 1) ^ P.d' := by positivity
    unfold Par.tau; field_simp
  have hF : ∀ (i : Fin P.d') (v : Fin P.d' → ℝ),
      ContDiff ℝ (P.m + 1) (fun r => F (Function.update v i r)) ∧
      ∀ x1 x2, |iteratedDeriv (P.m + 1) (fun r => F (Function.update v i r)) x1 -
        iteratedDeriv (P.m + 1) (fun r => F (Function.update v i r)) x2| ≤ P.L * |x1 - x2| ^ P.β := by
    intro i v
    set u : E P.d := WithLp.toLp 2 (Fin.insertNth j c (Function.update v i 0)) with hu
    set e : E P.d := EuclideanSpace.single (j.succAbove i) (1 : ℝ) with he
    have heq : (fun r => F (Function.update v i r)) = fun r => f (u + r • e) - f s.x := by
      funext r
      simp only [hF_def]
      congr 2
      ext k
      rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k', rfl⟩
      · simp [hu, he]
      · simp only [hu, he, PiLp.add_apply, PiLp.smul_apply,
          Fin.insertNth_apply_succAbove, PiLp.single_apply, Fin.succAbove_right_inj,
          Function.update_apply, smul_eq_mul]
        split_ifs <;> simp
    obtain ⟨h1, h2⟩ := line_holder (P.m + 1) P.β P.L hβ0 hβ1 hL f hf u e
    rw [heq]
    refine ⟨h1.sub contDiff_const, fun x1 x2 => ?_⟩
    have hid : ∀ x, iteratedDeriv (P.m + 1) (fun r : ℝ => f (u + r • e) - f s.x) x =
        iteratedDeriv (P.m + 1) (fun r : ℝ => f (u + r • e)) x := by
      intro x
      rw [show (fun r : ℝ => f (u + r • e) - f s.x) = fun r : ℝ => -f s.x + f (u + r • e) from
        funext fun r => by ring]
      exact iteratedDeriv_const_add (Nat.succ_pos _) _
    rw [hid, hid]
    have := h2 x1 x2
    have hne : ‖e‖ = 1 := by simp [he]
    rwa [hne, Real.one_rpow, mul_one] at this
  have herr := tmodel_err (P.m + 1) P.β P.L (P.rr t / 2 ^ J) hβ0 hβ1 hL a' cw hcwpos hcwW F hF z hz
  rw [algmodel_nu] at herr
  have hJs := J_spec hV t
  rw [← hJ] at hJs
  rw [hFhat, ← hFz]
  have e1 : tmodel (P.m + 1) a' cw (fun σ => P.val sampler t ω s A ht J q (K σ)) z - F z =
      tmodel (P.m + 1) a' cw
        (fun σ => P.val sampler t ω s A ht J q (K σ) - F (tnode (P.m + 1) a' cw σ)) z +
      (tmodel (P.m + 1) a' cw (fun σ => F (tnode (P.m + 1) a' cw σ)) z - F z) := by
    rw [hsplit]; ring
  rw [e1]
  calc _ ≤ |tmodel (P.m + 1) a' cw
        (fun σ => P.val sampler t ω s A ht J q (K σ) - F (tnode (P.m + 1) a' cw σ)) z| +
      |tmodel (P.m + 1) a' cw (fun σ => F (tnode (P.m + 1) a' cw σ)) z - F z| := abs_add_le _ _
    _ ≤ P.eps0 t / 8 + P.eps0 t / 8 := by gcongr <;> linarith
    _ = P.eps0 t / 4 := by ring
theorem model_acc (hV : P.Valid) (f : E P.d → ℝ) (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f)
    (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ht : t < P.T) (ω : Ω) (s : St P) (hs : P.WF t s)
    (A : P.QI t → E P.d) (hacc : P.EdgeAcc sampler t ω s A ht f) :
    ∀ y ∈ P.Esep s t, |P.phiHat sampler t ω s A ht y - (f y - f s.x + P.epsT t * ‖y - s.x‖)| ≤
      P.eps0 t / 4 := by
  intro y hy
  obtain ⟨hyj, hyb⟩ := hy
  rw [Par.phiHat]
  split_ifs with h
  · have := algmodel_Fhat hV f hf sampler t ht ω s hs A hacc 0 y hyb h
    convert this using 2; ring
  · have h1 : y (P.jj t) = P.sepc s t 1 := hyj.resolve_left h
    have := algmodel_Fhat hV f hf sampler t ht ω s hs A hacc 1 y hyb h1
    convert this using 2; ring
theorem algmodel_esep_compact (hV : P.Valid) (t : ℕ) (s : St P) (hs : P.WF t s) :
    IsCompact (P.Esep s t) := by
  have hsub : P.Esep s t ⊆ boxS s.a s.b := by
    intro y ⟨hyj, hyb⟩ i
    by_cases hi : i = P.jj t
    · subst hi
      rcases hyj with h | h <;> rw [h] <;> exact algmodel_sepc_mem hV t s hs _
    · exact hyb i hi
  refine (geom_boxS_compact s.a s.b).of_isClosed_subset ?_ hsub
  have hc : ∀ i, Continuous fun y : E P.d => y i := fun i => by fun_prop
  have : P.Esep s t = ({y : E P.d | y (P.jj t) = P.sepc s t 0} ∪ {y | y (P.jj t) = P.sepc s t 1}) ∩
      ⋂ i, ⋂ (_ : i ≠ P.jj t), ({y : E P.d | s.a i ≤ y i} ∩ {y | y i ≤ s.b i}) := by
    ext y; simp [Par.Esep]
  rw [this]
  refine IsClosed.inter (IsClosed.union ?_ ?_) (isClosed_iInter fun i => isClosed_iInter fun _ => ?_)
  · exact isClosed_eq (hc _) continuous_const
  · exact isClosed_eq (hc _) continuous_const
  · exact (isClosed_le continuous_const (hc i)).inter (isClosed_le (hc i) continuous_const)
theorem algmodel_esep_nonempty (hV : P.Valid) (t : ℕ) (s : St P) (hs : P.WF t s) :
    (P.Esep s t).Nonempty := by
  refine ⟨P.pos s t 0 0 (fun _ => 0), Or.inl (algmodel_pos_same _ _ _ _ _), fun i hi => ?_⟩
  exact algmodel_pos_mem hV t s hs 0 _ (fun _ => Nat.zero_le _) i
theorem step_guarantee (hV : P.Valid) (f : E P.d → ℝ) (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f)
    (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ht : t < P.T) (ω : Ω) (s : St P) (hs : P.WF t s)
    (A : P.QI t → E P.d) (hacc : P.EdgeAcc sampler t ω s A ht f) :
    f (P.stepX sampler t ω s A ht) - f s.x + P.epsT t * ‖P.stepX sampler t ω s A ht - s.x‖ ≤ 0 ∧
    ∀ y ∈ P.Esep s t, -(P.eps0 t) ≤ (f y - f s.x + P.epsT t * ‖y - s.x‖) -
      (f (P.stepX sampler t ω s A ht) - f s.x + P.epsT t * ‖P.stepX sampler t ω s A ht - s.x‖) := by
  have hacc' := model_acc hV f hf sampler t ht ω s hs A hacc
  have he0 := eps0_pos hV t
  set ph := P.phiHat sampler t ω s A ht with hph
  set φ : E P.d → ℝ := fun y => f y - f s.x + P.epsT t * ‖y - s.x‖ with hφ
  have hφc : Continuous φ := by
    have := hf.1.continuous
    fun_prop
  obtain ⟨zm, hzm, hmin⟩ := (algmodel_esep_compact hV t s hs).exists_isMinOn
    (algmodel_esep_nonempty hV t s hs) hφc.continuousOn
  have hex : ∃ z ∈ P.Esep s t, ∀ y ∈ P.Esep s t, ph z ≤ ph y + P.eps0 t / 2 := by
    refine ⟨zm, hzm, fun y hy => ?_⟩
    have h1 := abs_le.mp (hacc' zm hzm)
    have h2 := abs_le.mp (hacc' y hy)
    have h3 : φ zm ≤ φ y := hmin hy
    simp only [hφ] at h3
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hzh := hex.choose_spec
  set zh := hex.choose with hzh_def
  have hstep : P.stepX sampler t ω s A ht = if ph zh ≤ -(P.eps0 t / 4) then zh else s.x := by
    simp only [Par.stepX]
    rw [dif_pos hex]
  have hφx : φ s.x = 0 := by simp [hφ]
  have hlow : ∀ y ∈ P.Esep s t, ph zh - 3 * P.eps0 t / 4 ≤ φ y := by
    intro y hy
    have h1 := abs_le.mp (hacc' y hy)
    have h2 := hzh.2 y hy
    simp only [hφ]
    linarith [h1.1]
  change φ (P.stepX sampler t ω s A ht) ≤ 0 ∧ ∀ y ∈ P.Esep s t, -(P.eps0 t) ≤ φ y -
    φ (P.stepX sampler t ω s A ht)
  rw [hstep]
  split_ifs with hacc2
  · have h1 := abs_le.mp (hacc' zh hzh.1)
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [hφ]; linarith [h1.1]
    · have := hlow y hy
      simp only [hφ] at this ⊢; linarith [h1.1]
  · refine ⟨hφx.le, fun y hy => ?_⟩
    have := hlow y hy
    rw [hφx]; push Not at hacc2; linarith
end Par
end HT
namespace HT
open Finset
theorem algedge_qD_mono (m n : ℕ) (β M M' : ℝ) (hMM : M ≤ M') : qD m n β M ≤ qD m n β M' := by
  unfold qD lagC; gcongr
theorem algedge_qbias_mono (m n K : ℕ) (β M M' : ℝ) (hMM : M ≤ M') :
    qbias m n K β M ≤ qbias m n K β M' := by
  unfold qbias lagD; split_ifs <;> gcongr
theorem algedge_qdev_mono (m n : ℕ) (β M M' ϑ : ℝ) (hMM : M ≤ M') :
    qdev m n β M ϑ ≤ qdev m n β M' ϑ := by
  unfold qdev; gcongr; exact algedge_qD_mono m n β M M' hMM
namespace Par
variable {P : Par} {Ω : Type}
noncomputable def gEdge (f : E P.d → ℝ) (s : St P) (t ℓ : ℕ) (q : Fin 2) (k : Fin P.d' → ℕ)
    (θ : ℝ) : ℝ :=
  inner ℝ (gradient f (P.par s t ℓ q k + θ • (P.pos s t ℓ q k - P.par s t ℓ q k)))
    (P.pos s t ℓ q k - P.par s t ℓ q k)
theorem algedge_smooth (hV : P.Valid) (f : E P.d → ℝ)
    (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f) (s : St P) (t ℓ : ℕ) (q : Fin 2)
    (k : Fin P.d' → ℕ) :
    ContDiff ℝ P.m (P.gEdge f s t ℓ q k) ∧
      ∀ x y : ℝ, |iteratedDeriv P.m (P.gEdge f s t ℓ q k) x -
        iteratedDeriv P.m (P.gEdge f s t ℓ q k) y| ≤
          (P.L * ‖P.pos s t ℓ q k - P.par s t ℓ q k‖ *
            ‖P.pos s t ℓ q k - P.par s t ℓ q k‖ ^ ((P.m : ℝ) + P.β)) * |x - y| ^ P.β :=
  gline_holder P.m P.β P.L hV.1 hV.2.1 hV.2.2.1 f hf _ _ _
theorem algedge_M_le (hV : P.Valid) (t ℓ : ℕ) (w : E P.d) (hw : ‖w‖ ≤ P.lam t ℓ) :
    P.L * ‖w‖ * ‖w‖ ^ ((P.m : ℝ) + P.β) ≤ P.Mg t ℓ := by
  have hβ0 := hV.1
  have hL := hV.2.2.1
  have hlam : 0 ≤ P.lam t ℓ := (norm_nonneg _).trans hw
  have hν : P.lam t ℓ ^ P.ν = P.lam t ℓ * P.lam t ℓ ^ ((P.m : ℝ) + P.β) := by
    have : P.ν = 1 + ((P.m : ℝ) + P.β) := by unfold ν; ring
    rw [this, Real.rpow_add' hlam (by positivity), Real.rpow_one]
  unfold Mg; rw [hν, mul_assoc]
  gcongr
theorem algedge_int (f : E P.d → ℝ) (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f) (s : St P)
    (t ℓ : ℕ) (q : Fin 2) (k : Fin P.d' → ℕ) :
    ∫ θ in (0 : ℝ)..1, P.gEdge f s t ℓ q k θ = f (P.pos s t ℓ q k) - f (P.par s t ℓ q k) := by
  unfold gEdge
  rw [seg_integral P.m P.β P.L f hf, add_sub_cancel]
theorem algedge_len (hV : P.Valid) (t : ℕ) (s : St P) (hs : P.WF t s) (ℓ : ℕ) (q : Fin 2)
    (k : Fin P.d' → Fin ((P.m + 1) * 2 ^ ℓ + 1)) :
    ‖P.pos s t ℓ q (fun j => k j) - P.par s t ℓ q (fun j => k j)‖ ≤ P.lam t ℓ :=
  edge_len hV t s hs ℓ q _ (fun i => Nat.lt_succ_iff.mp (k i).isLt)
theorem algedge_query_node (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P)
    (ℓ : Fin (P.J t + 1)) (h1 : Fin (if t < P.T then 1 else 0)) (q : Fin 2)
    (k : Fin P.d' → Fin ((P.m + 1) * 2 ^ (ℓ : ℕ) + 1)) (i : Fin (P.nsub t ℓ)) (σ : Fin (P.m + 1)) :
    P.query sampler t ω s (Sum.inl ⟨ℓ, h1, q, k, i, σ.castSucc⟩) =
      P.par s t ℓ q (fun j => k j) + qnode P.m (P.nsub t ℓ) i σ •
        (P.pos s t ℓ q (fun j => k j) - P.par s t ℓ q (fun j => k j)) := by
  simp only [query]
  rw [frac, dif_pos (show (σ.castSucc : ℕ) < P.m + 1 from σ.isLt)]
  rfl
theorem algedge_query_last (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ω : Ω) (s : St P)
    (ℓ : Fin (P.J t + 1)) (h1 : Fin (if t < P.T then 1 else 0)) (q : Fin 2)
    (k : Fin P.d' → Fin ((P.m + 1) * 2 ^ (ℓ : ℕ) + 1)) (i : Fin (P.nsub t ℓ)) :
    P.query sampler t ω s (Sum.inl ⟨ℓ, h1, q, k, i, Fin.last _⟩) =
      P.par s t ℓ q (fun j => k j) + qsamp (P.nsub t ℓ) (P.Kg (P.nsub t ℓ)) i
        (P.smpOf sampler t ω ℓ q k i) •
        (P.pos s t ℓ q (fun j => k j) - P.par s t ℓ q (fun j => k j)) := by
  simp only [query]
  rw [frac, dif_neg (by simp)]
theorem det_edgeAcc (hV : P.Valid) (hrand : P.rand = false) (f : E P.d → ℝ)
    (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f) (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ)
    (ht : t < P.T) (ω : Ω) (s : St P) (hs : P.WF t s) :
    P.EdgeAcc sampler t ω s (fun i => gradient f (P.query sampler t ω s i)) ht f := by
  intro ℓ q k
  have hn : 0 < P.nsub t ℓ := P.nsub_pos t ℓ
  have hspec := P.nsub_spec hV t ℓ ht
  have hest : P.est sampler t ω s (fun i => gradient f (P.query sampler t ω s i)) ht ℓ q k =
      qdet P.m (P.nsub t ℓ) (fun i σ => P.gEdge f s t ℓ q (fun j => k j)
        (qnode P.m (P.nsub t ℓ) i σ)) := by
    simp only [est, hrand, Bool.false_eq_true, if_false]
    congr 1
    funext i σ
    rw [algedge_query_node]; rfl
  rw [hest, ← algedge_int f hf]
  obtain ⟨hg, hH⟩ := algedge_smooth hV f hf s t ℓ q (fun j => k j)
  have hM0 : 0 ≤ P.L * ‖P.pos s t ℓ q (fun j => k j) - P.par s t ℓ q (fun j => k j)‖ *
      ‖P.pos s t ℓ q (fun j => k j) - P.par s t ℓ q (fun j => k j)‖ ^ ((P.m : ℝ) + P.β) := by
    have := hV.2.2.1; positivity
  refine (qdet_err P.m _ hn P.β _ hV.1 hV.2.1 hM0 _ hg (fun x _ y _ => hH x y)).trans ?_
  refine (algedge_qD_mono _ _ _ _ _ (algedge_M_le hV t ℓ _ (algedge_len hV t s hs ℓ q k))).trans ?_
  have h2 := hspec.2
  simp only [hrand, Bool.false_eq_true, if_false] at h2
  exact h2
noncomputable def estR (f : E P.d → ℝ) (t : ℕ) (s : St P) (ℓ : ℕ) (q : Fin 2) (k : Fin P.d' → ℕ)
    (u : Fin (P.nsub t ℓ) → Fin (P.Kg (P.nsub t ℓ))) : ℝ :=
  qrand P.m (P.nsub t ℓ) (P.Kg (P.nsub t ℓ))
    (fun i σ => P.gEdge f s t ℓ q k (qnode P.m (P.nsub t ℓ) i σ))
    (fun i => P.gEdge f s t ℓ q k (qsamp (P.nsub t ℓ) (P.Kg (P.nsub t ℓ)) i (u i))) u
theorem est_rand_eq (hrand : P.rand = true) (f : E P.d → ℝ) (t : ℕ) (ht : t < P.T) (ω : P.Seed)
    (s : St P) (ℓ : Fin (P.J t + 1)) (q : Fin 2) (k : Fin P.d' → Fin ((P.m + 1) * 2 ^ (ℓ : ℕ) + 1)) :
    P.est P.randSampler t ω s (fun i => gradient f (P.query P.randSampler t ω s i)) ht ℓ q k =
      P.estR f t s ℓ q (fun j => k j) (ω ⟨⟨t, ht⟩, ℓ, q, k⟩) := by
  simp only [est, hrand, if_true, qrandN, estR, qrand]
  congr 1
  · congr 1; funext i σ; rw [algedge_query_node]; rfl
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have hs : P.smpOf P.randSampler t ω ℓ q k i = (ω ⟨⟨t, ht⟩, ℓ, q, k⟩ i : ℕ) := by
      simp only [smpOf, dif_pos ht, randSampler]
      rw [dif_pos i.isLt]
    simp only [algedge_query_last, algedge_query_node, hs, gEdge]
theorem rand_edge_count (hV : P.Valid) (hrand : P.rand = true) (f : E P.d → ℝ)
    (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f) (t : ℕ) (ht : t < P.T) (s : St P)
    (hs : P.WF t s) (ℓ : Fin (P.J t + 1)) (q : Fin 2)
    (k : Fin P.d' → Fin ((P.m + 1) * 2 ^ (ℓ : ℕ) + 1)) :
    ((univ.filter (fun u : Fin (P.nsub t ℓ) → Fin (P.Kg (P.nsub t ℓ)) =>
        P.xi t < |P.estR f t s ℓ q (fun j => k j) u -
          (f (P.pos s t ℓ q (fun j => k j)) - f (P.par s t ℓ q (fun j => k j)))|)).card : ℝ) ≤
      P.theta * Fintype.card (Fin (P.nsub t ℓ) → Fin (P.Kg (P.nsub t ℓ))) := by
  have hn : 0 < P.nsub t ℓ := P.nsub_pos t ℓ
  have hK : 0 < P.Kg (P.nsub t ℓ) := by unfold Kg; positivity
  have hspec := P.nsub_spec hV t ℓ ht
  have hθ := P.theta_pos hV t ht
  obtain ⟨hg, hH⟩ := algedge_smooth hV f hf s t ℓ q (fun j => k j)
  have hM0 : 0 ≤ P.L * ‖P.pos s t ℓ q (fun j => k j) - P.par s t ℓ q (fun j => k j)‖ *
      ‖P.pos s t ℓ q (fun j => k j) - P.par s t ℓ q (fun j => k j)‖ ^ ((P.m : ℝ) + P.β) := by
    have := hV.2.2.1; positivity
  have hMle := algedge_M_le hV t ℓ _ (algedge_len hV t s hs ℓ q k)
  have hxi := hspec.2
  simp only [hrand, if_true] at hxi
  have hxi' := (add_le_add (algedge_qbias_mono P.m (P.nsub t ℓ) (P.Kg (P.nsub t ℓ)) P.β _ _ hMle)
      (algedge_qdev_mono P.m (P.nsub t ℓ) P.β _ _ P.theta hMle)).trans hxi
  have hcount := qrand_count P.m (P.nsub t ℓ) (P.Kg (P.nsub t ℓ)) hn hK P.β _ P.theta hV.1
    hV.2.1 hM0 hθ.1 hθ.2 _ hg (fun x _ y _ => hH x y)
  rw [algedge_int f hf] at hcount
  have hcard : (Fintype.card (Fin (P.nsub t ℓ) → Fin (P.Kg (P.nsub t ℓ))) : ℝ) =
      (P.Kg (P.nsub t ℓ) : ℝ) ^ P.nsub t ℓ := by
    simp [Fintype.card_fin]
  rw [hcard]
  refine le_trans ?_ hcount
  exact_mod_cast Finset.card_le_card (fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact lt_of_le_of_lt hxi' hu)
end Par
end HT
namespace HT
open Finset
theorem alginv_abs_le_norm {d : ℕ} (v : E d) (i : Fin d) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
theorem alginv_norm_le {d : ℕ} (v : E d) (B : ℝ) (hB : ∀ c, |v c| ≤ B) : ‖v‖ ≤ d * B := by
  rw [EuclideanSpace.norm_eq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, hd⟩)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : ∑ c, ‖v c‖ ^ 2 ≤ ((d : ℝ) * B) ^ 2 := by
    calc ∑ c, ‖v c‖ ^ 2 ≤ ∑ _c : Fin d, B ^ 2 :=
          Finset.sum_le_sum fun c _ =>
            pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hB c) 2
      _ = (d : ℝ) * B ^ 2 := by simp
      _ ≤ ((d : ℝ) * B) ^ 2 := by nlinarith [sq_nonneg B]
  calc Real.sqrt (∑ c, ‖v c‖ ^ 2) ≤ Real.sqrt (((d : ℝ) * B) ^ 2) := Real.sqrt_le_sqrt h
    _ = (d : ℝ) * B := Real.sqrt_sq (by positivity)
namespace Par
variable {P : Par} {Ω : Type}
def Inv (f : E P.d → ℝ) (t : ℕ) (s : St P) : Prop :=
  ∀ y ∈ boxS s.a s.b, certified P.cube s.a s.b y → 0 < f y - f s.x + P.epsT t * ‖y - s.x‖
theorem inv_init_unc (hV : P.Valid) (hcube : P.cube = false) (f : E P.d → ℝ) (Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : ∀ y, f P.x0 - f y ≤ Δ) (hr0 : P.r0 = 16 * Δ / P.ε)
    (ha0 : ∀ i, P.a0 i = P.x0 i - P.r0 / 2) : P.Inv f 0 P.init := by
  obtain ⟨-, -, -, hε, hr0pos, -⟩ := hV
  unfold Inv
  intro y _ hc
  obtain ⟨i, hi⟩ := hc
  have hyi : P.r0 / 2 ≤ |y i - P.x0 i| := by
    rcases hi with ⟨h, -⟩ | ⟨h, -⟩
    · have e : y i - P.x0 i = -(P.r0 / 2) := by
        rw [h]; simp only [init]; rw [ha0]; ring
      rw [e, abs_neg, abs_of_pos (by positivity)]
    · have e : y i - P.x0 i = P.r0 / 2 := by
        rw [h]; simp only [init]; rw [ha0]; ring
      rw [e, abs_of_pos (by positivity)]
  have hn : P.r0 / 2 ≤ ‖y - P.x0‖ := by
    refine hyi.trans ?_
    have := alginv_abs_le_norm (y - P.x0) i
    simpa using this
  have hx : (P.init).x = P.x0 := rfl
  rw [hx]
  have hE : P.epsT 0 = P.ε / 4 := by simp [epsT]
  rw [hE]
  have h1 : P.ε / 4 * (P.r0 / 2) ≤ P.ε / 4 * ‖y - P.x0‖ :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have h2 : P.ε / 4 * (P.r0 / 2) = 2 * Δ := by
    rw [hr0]; field_simp; ring
  have := hgap y
  linarith
theorem inv_init_cube (hcube : P.cube = true) (ha0 : ∀ i, P.a0 i = 0) (hr0 : P.r0 = 1)
    (f : E P.d → ℝ) : P.Inv f 0 P.init := by
  unfold Inv
  intro y _ hc
  exfalso
  obtain ⟨i, hi⟩ := hc
  rcases hi with ⟨-, h⟩ | ⟨-, h⟩
  · exact h ⟨hcube, by simp [init, ha0]⟩
  · exact h ⟨hcube, by simp [init, ha0, hr0]⟩
theorem inv_step (hV : P.Valid) (f : E P.d → ℝ) (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f)
    (sampler : Ω → P.SIdx → ℕ → ℕ) (t : ℕ) (ht : t < P.T) (ω : Ω) (s : St P) (hs : P.WF t s)
    (hinv : P.Inv f t s) (A : P.QI t → E P.d) (hacc : P.EdgeAcc sampler t ω s A ht f) :
    P.Inv f (t + 1) (P.update sampler t ω s A) := by
  obtain ⟨hβ0, hβ1, hL, hε, hr0⟩ := valid_pos hV
  have hΔs := Δs_pos hV
  have hrr := rr_pos hV t
  have heps0 : P.eps0 t = P.rr t * P.Δs / 12 := rfl
  have hepsT : 0 ≤ P.epsT t := by unfold epsT; positivity
  have hsucc : P.epsT (t + 1) = P.epsT t + P.Δs := epsT_succ t
  obtain ⟨hg1, hg2⟩ := step_guarantee hV f hf sampler t ht ω s hs A hacc
  have hr : s.b (P.jj t) - s.a (P.jj t) = P.rr t := by rw [hs.1, sideL_jj]
  obtain ⟨x', hx'⟩ : ∃ x', P.stepX sampler t ω s A ht = x' := ⟨_, rfl⟩
  rw [hx'] at hg1 hg2
  have key_old : ∀ y, 0 < f y - f s.x + P.epsT t * ‖y - s.x‖ →
      0 < f y - f x' + P.epsT (t + 1) * ‖y - x'‖ := by
    intro y hy
    have tri : ‖y - s.x‖ ≤ ‖y - x'‖ + ‖x' - s.x‖ := norm_sub_le_norm_sub_add_norm_sub y x' s.x
    rw [hsucc]
    have h1 : P.epsT t * ‖y - s.x‖ ≤ P.epsT t * (‖y - x'‖ + ‖x' - s.x‖) :=
      mul_le_mul_of_nonneg_left tri hepsT
    have h2 : 0 ≤ P.Δs * ‖y - x'‖ := by positivity
    nlinarith
  have key_new : ∀ y ∈ P.Esep s t, P.rr t / 6 ≤ ‖y - x'‖ →
      0 < f y - f x' + P.epsT (t + 1) * ‖y - x'‖ := by
    intro y hy hd
    have h0 := hg2 y hy
    have tri : ‖y - s.x‖ ≤ ‖y - x'‖ + ‖x' - s.x‖ := norm_sub_le_norm_sub_add_norm_sub y x' s.x
    rw [hsucc]
    have h1 : P.epsT t * ‖y - s.x‖ ≤ P.epsT t * (‖y - x'‖ + ‖x' - s.x‖) :=
      mul_le_mul_of_nonneg_left tri hepsT
    have h3 : P.Δs * (P.rr t / 6) ≤ P.Δs * ‖y - x'‖ := mul_le_mul_of_nonneg_left hd hΔs.le
    rw [heps0] at h0
    nlinarith
  have hcoord : ∀ y : E P.d, |y (P.jj t) - x' (P.jj t)| ≤ ‖y - x'‖ := by
    intro y
    have := alginv_abs_le_norm (y - x') (P.jj t)
    simpa using this
  unfold Inv
  simp only [update, dif_pos ht, hx']
  split_ifs with hcut
  · dsimp only
    intro y hy hc
    have hold : y ∈ boxS s.a s.b := by
      intro k
      have hk := hy k
      by_cases hkj : k = P.jj t
      · subst hkj
        rw [Function.update_self] at hk
        exact ⟨by linarith [hk.1], hk.2⟩
      · rw [Function.update_of_ne hkj] at hk
        exact hk
    obtain ⟨i, hi⟩ := hc
    by_cases hij : i = P.jj t
    · subst hij
      rcases hi with ⟨h, -⟩ | ⟨h, hnc⟩
      · rw [Function.update_self] at h
        refine key_new y ⟨Or.inl (by rw [h]; unfold sepc; simp), fun k hk => ?_⟩ ?_
        · have := hy k
          rw [Function.update_of_ne hk] at this
          exact this
        · refine le_trans ?_ (hcoord y)
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          rw [h]; linarith
      · exact key_old y (hinv y hold ⟨_, Or.inr ⟨h, hnc⟩⟩)
    · rcases hi with ⟨h, hnc⟩ | ⟨h, hnc⟩
      · rw [Function.update_of_ne hij] at h hnc
        exact key_old y (hinv y hold ⟨i, Or.inl ⟨h, hnc⟩⟩)
      · exact key_old y (hinv y hold ⟨i, Or.inr ⟨h, hnc⟩⟩)
  · dsimp only
    intro y hy hc
    have hold : y ∈ boxS s.a s.b := by
      intro k
      have hk := hy k
      by_cases hkj : k = P.jj t
      · subst hkj
        rw [Function.update_self] at hk
        exact ⟨hk.1, by linarith [hk.2]⟩
      · rw [Function.update_of_ne hkj] at hk
        exact hk
    obtain ⟨i, hi⟩ := hc
    by_cases hij : i = P.jj t
    · subst hij
      rcases hi with ⟨h, hnc⟩ | ⟨h, -⟩
      · exact key_old y (hinv y hold ⟨_, Or.inl ⟨h, hnc⟩⟩)
      · rw [Function.update_self] at h
        refine key_new y ⟨Or.inr (by rw [h]; unfold sepc; simp; ring), fun k hk => ?_⟩ ?_
        · have := hy k
          rw [Function.update_of_ne hk] at this
          exact this
        · refine le_trans ?_ (hcoord y)
          refine le_trans ?_ (le_abs_self _)
          rw [h]; push Not at hcut; linarith
    · rcases hi with ⟨h, hnc⟩ | ⟨h, hnc⟩
      · exact key_old y (hinv y hold ⟨i, Or.inl ⟨h, hnc⟩⟩)
      · rw [Function.update_of_ne hij] at h hnc
        exact key_old y (hinv y hold ⟨i, Or.inr ⟨h, hnc⟩⟩)
theorem alginv_model_acc (hV : P.Valid) (f : E P.d → ℝ) (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f)
    (s : St P) (hs : P.WF P.T s)
    (hG : ∀ σ, s.G σ = gradient f (WithLp.toLp 2 (fun c => s.a c + (s.b c - s.a c) * nd P.m (σ c))))
    (w : E P.d) (hw : w ∈ boxS s.a s.b) : ‖P.Qt s w - gradient f w‖ ≤ P.ε / 8 := by
  obtain ⟨hβ0, hβ1, hL, hε, hr0⟩ := valid_pos hV
  set W : ℝ := P.r0 * (2 / 3 : ℝ) ^ P.K0 with hWdef
  have hsl : ∀ i, s.b i - s.a i = W := fun i => (hs.1 i).trans (sideL_T hV i)
  have hWpos : 0 < W := by positivity
  have hcoordB : ∀ c0 : Fin P.d, |(P.Qt s w - gradient f w) c0| ≤
      tE P.d P.m * P.L * W ^ ((P.m : ℝ) + P.β) := by
    intro c0
    set F : (Fin P.d → ℝ) → ℝ := fun z => (gradient f (WithLp.toLp 2 z)) c0 with hF
    have hQ : (P.Qt s w) c0 = tmodel P.m s.a (fun i => s.b i - s.a i)
        (fun σ => F (tnode P.m s.a (fun i => s.b i - s.a i) σ)) (fun i => w i) := by
      rw [show (fun σ => F (tnode P.m s.a (fun i => s.b i - s.a i) σ)) = fun σ => (s.G σ) c0 from by
        funext σ; rw [hG]; rfl]
      simp [Qt, tmodel, mul_comm]
    have hgw : (gradient f w) c0 = F (fun i => w i) := by simp [hF]
    have hFl : ∀ (i : Fin P.d) (z : Fin P.d → ℝ), ContDiff ℝ P.m (fun s => F (Function.update z i s)) ∧
        ∀ x y, |iteratedDeriv P.m (fun s => F (Function.update z i s)) x -
          iteratedDeriv P.m (fun s => F (Function.update z i s)) y| ≤ P.L * |x - y| ^ P.β := by
      intro i z
      have heq : (fun s => F (Function.update z i s)) = fun s : ℝ =>
          inner ℝ (gradient f (WithLp.toLp 2 (Function.update z i 0) + s • EuclideanSpace.single i 1))
            (EuclideanSpace.single c0 (1 : ℝ)) := by
        funext r
        have hpt : WithLp.toLp 2 (Function.update z i r) = WithLp.toLp 2 (Function.update z i 0) +
            r • EuclideanSpace.single i (1 : ℝ) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [EuclideanSpace.inner_single_right]
        simp only [hF, one_mul, conj_trivial]
        rw [hpt]
      rw [heq]
      obtain ⟨h1, h2⟩ := gline_holder P.m P.β P.L hβ0 hβ1 hL f hf
        (WithLp.toLp 2 (Function.update z i 0)) (EuclideanSpace.single i 1)
        (EuclideanSpace.single c0 (1 : ℝ))
      refine ⟨h1, fun x y => ?_⟩
      have := h2 x y
      simpa [PiLp.norm_single] using this
    have herr := tmodel_err P.m P.β P.L W hβ0 hβ1 hL s.a (fun i => s.b i - s.a i)
      (fun i => by rw [hsl]; exact hWpos) (fun i => (hsl i).le) F hFl (fun i => w i)
      (fun i => ⟨(hw i).1, by linarith [(hw i).2]⟩)
    rw [PiLp.sub_apply, hQ, hgw]
    exact herr
  calc ‖P.Qt s w - gradient f w‖ ≤ (P.d : ℝ) * (tE P.d P.m * P.L * W ^ ((P.m : ℝ) + P.β)) :=
        alginv_norm_le _ _ hcoordB
    _ = (P.d : ℝ) * tE P.d P.m * P.L * W ^ ((P.m : ℝ) + P.β) := by ring
    _ ≤ P.ε / 8 := K0_spec hV
theorem output_ok (hV : P.Valid) (f : E P.d → ℝ) (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f)
    (s : St P) (hs : P.WF P.T s) (hinv : P.Inv f P.T s)
    (hG : ∀ σ, s.G σ = gradient f (WithLp.toLp 2 (fun c => s.a c + (s.b c - s.a c) * nd P.m (σ c)))) :
    (P.cube = false → ‖gradient f (P.output s)‖ ≤ P.ε) ∧
    (P.cube = true → P.output s ∈ GeomDRSub.cube P.d ∧
      ∀ γ : ℝ, 0 < γ → ‖HOTrap.projGrad f γ (P.output s)‖ ≤ P.ε) := by
  obtain ⟨hβ0, hβ1, hL, hε, hr0⟩ := valid_pos hV
  have hdiff : Differentiable ℝ f :=
    holderClass_differentiable (P.m + 1) (by omega) P.β P.L f hf
  have hacc := fun w hw => alginv_model_acc hV f hf s hs hG w hw
  have hη0 : 0 ≤ P.epsT P.T := by unfold epsT; have := Δs_pos hV; positivity
  have hη1 := epsT_le hV P.T le_rfl
  have hab : ∀ i, s.a i < s.b i := fun i => by
    have := hs.1 i; have := sideL_pos hV P.T i; linarith
  obtain ⟨z, hz, hvi⟩ := exists_vi P.cube f hdiff s.a s.b hab hs.2.2 s.x hs.2.1 (P.epsT P.T) hη0 hinv
  have hCS : ∀ w ∈ boxS s.a s.b, ∀ y : E P.d,
      |inner ℝ (P.Qt s w) (y - w) - inner ℝ (gradient f w) (y - w)| ≤ P.ε / 8 * ‖y - w‖ := by
    intro w hw y
    rw [← inner_sub_left]
    calc _ ≤ ‖P.Qt s w - gradient f w‖ * ‖y - w‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hacc w hw) (norm_nonneg _)
  have hz_ok : P.outOK s z := by
    refine ⟨hz, fun y hy => ?_⟩
    have h1 := hvi y hy
    have h2 := (abs_le.mp (hCS z hz y)).1
    have h3 := mul_le_mul_of_nonneg_right hη1 (norm_nonneg (y - z))
    have h4 := norm_nonneg (y - z)
    nlinarith
  have hex : ∃ w, P.outOK s w := ⟨z, hz_ok⟩
  have hout : P.outOK s (P.output s) := by
    unfold output; rw [dif_pos hex]; exact hex.choose_spec
  obtain ⟨hwbox, hwvi⟩ := hout
  have hvi' : ∀ y ∈ Xset P.cube, -(7 * P.ε / 8 * ‖y - P.output s‖) ≤
      inner ℝ (gradient f (P.output s)) (y - P.output s) := by
    intro y hy
    have h1 := hwvi y hy
    have h2 := (abs_le.mp (hCS _ hwbox y)).2
    have h4 := norm_nonneg (y - P.output s)
    nlinarith
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have := norm_le_of_vi (gradient f (P.output s)) (P.output s) (7 * P.ε / 8) (by positivity)
      (fun y => hvi' y (by simp [Xset, hc]))
    linarith
  · have hwc : P.output s ∈ GeomDRSub.cube P.d := fun i =>
      ⟨((hs.2.2 hc i).1).trans (hwbox i).1, (hwbox i).2.trans (hs.2.2 hc i).2⟩
    refine ⟨hwc, fun γ hγ => ?_⟩
    have := projGrad_le_of_vi f (P.output s) hwc (7 * P.ε / 8) (by positivity)
      (fun y hy => hvi' y (by simpa [Xset, hc] using hy)) γ hγ
    linarith
end Par
end HT
namespace HT
open Finset
namespace Par
variable {P : Par}
def Spec (P : Par) (f : E P.d → ℝ) (w : E P.d) : Prop :=
  (P.cube = false → ‖gradient f w‖ ≤ P.ε) ∧
  (P.cube = true → w ∈ GeomDRSub.cube P.d ∧ ∀ γ : ℝ, 0 < γ → ‖HOTrap.projGrad f γ w‖ ≤ P.ε)
noncomputable def algrunSt {Ω : Type} (sampler : Ω → P.SIdx → ℕ → ℕ) (f : E P.d → ℝ) (ω : Ω)
    (t : ℕ) : St P :=
  (P.machine sampler).trueState (gradient f) ω t
theorem algrunSt_succ {Ω : Type} (sampler : Ω → P.SIdx → ℕ → ℕ) (f : E P.d → ℝ) (ω : Ω) (t : ℕ) :
    algrunSt sampler f ω (t + 1) = P.update sampler t ω (algrunSt sampler f ω t)
      (fun i => gradient f (P.query sampler t ω (algrunSt sampler f ω t) i)) := rfl
theorem algrun_wf_congr {t : ℕ} {s s' : St P} (ha : s'.a = s.a) (hb : s'.b = s.b)
    (hx : s'.x = s.x) (h : P.WF t s) : P.WF t s' := by
  unfold WF at *; rw [ha, hb, hx]; exact h
theorem algrun_inv_congr {f : E P.d → ℝ} {t : ℕ} {s s' : St P} (ha : s'.a = s.a) (hb : s'.b = s.b)
    (hx : s'.x = s.x) (h : P.Inv f t s) : P.Inv f t s' := by
  unfold Inv at *; rw [ha, hb, hx]; exact h
theorem algrun_main (hV : P.Valid) (f : E P.d → ℝ) (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f)
    {Ω : Type} (sampler : Ω → P.SIdx → ℕ → ℕ) (ω : Ω) (hwf : P.WF 0 P.init)
    (hinv : P.Inv f 0 P.init)
    (hacc : ∀ t (ht : t < P.T), P.WF t (algrunSt sampler f ω t) →
      P.EdgeAcc sampler t ω (algrunSt sampler f ω t)
        (fun i => gradient f (P.query sampler t ω (algrunSt sampler f ω t) i)) ht f) :
    P.Spec f ((P.machine sampler).toBatchAlg.run (gradient f) ω) := by
  have key : ∀ t, t ≤ P.T → P.WF t (algrunSt sampler f ω t) ∧ P.Inv f t (algrunSt sampler f ω t) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨hwf, hinv⟩
    | succ t ih =>
      intro h
      have ht : t < P.T := by omega
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [algrunSt_succ]
      exact ⟨wf_update hV sampler t ht ω _ h1 _,
        inv_step hV f hf sampler t ht ω _ h1 h2 _ (hacc t ht h1)⟩
  obtain ⟨hw, hi⟩ := key P.T le_rfl
  obtain ⟨ha, hb, hx, hG⟩ := update_T sampler ω (algrunSt sampler f ω P.T)
    (fun i => gradient f (P.query sampler P.T ω (algrunSt sampler f ω P.T) i))
  have hrun : (P.machine sampler).toBatchAlg.run (gradient f) ω =
      P.output (P.update sampler P.T ω (algrunSt sampler f ω P.T)
        (fun i => gradient f (P.query sampler P.T ω (algrunSt sampler f ω P.T) i))) := by
    rw [Machine.run_eq]; rfl
  rw [hrun]
  exact output_ok hV f hf _ (algrun_wf_congr ha hb hx hw) (algrun_inv_congr ha hb hx hi)
    (fun σ => by rw [hG σ, ha, hb]; rfl)
section congr
variable {Ω Ω' : Type} (sampler : Ω → P.SIdx → ℕ → ℕ) (sampler' : Ω' → P.SIdx → ℕ → ℕ) (t : ℕ)
  (ω : Ω) (ω' : Ω')
theorem algrun_query_congr (h : P.smpOf sampler t ω = P.smpOf sampler' t ω') :
    P.query sampler t ω = P.query sampler' t ω' := by
  funext s i
  rcases i with ⟨ℓ, a, q, k, i, σ⟩ | ⟨a, σ⟩
  · simp only [query]; rw [h]
  · rfl
theorem algrun_est_congr (h : P.smpOf sampler t ω = P.smpOf sampler' t ω') :
    P.est sampler t ω = P.est sampler' t ω' := by
  funext s A ht ℓ q k
  unfold est; rw [h]
theorem algrun_val_congr (h : P.smpOf sampler t ω = P.smpOf sampler' t ω') :
    P.val sampler t ω = P.val sampler' t ω' := by
  funext s A ht ℓ q k
  unfold val; rw [algrun_est_congr sampler sampler' t ω ω' h]
theorem algrun_Fhat_congr (h : P.smpOf sampler t ω = P.smpOf sampler' t ω') :
    P.Fhat sampler t ω = P.Fhat sampler' t ω' := by
  funext s A ht q y
  unfold Fhat; rw [algrun_val_congr sampler sampler' t ω ω' h]
theorem algrun_phiHat_congr (h : P.smpOf sampler t ω = P.smpOf sampler' t ω') :
    P.phiHat sampler t ω = P.phiHat sampler' t ω' := by
  funext s A ht y
  unfold phiHat; rw [algrun_Fhat_congr sampler sampler' t ω ω' h]
theorem algrun_stepX_congr (h : P.smpOf sampler t ω = P.smpOf sampler' t ω') :
    P.stepX sampler t ω = P.stepX sampler' t ω' := by
  funext s A ht
  unfold stepX; rw [algrun_phiHat_congr sampler sampler' t ω ω' h]
theorem algrun_update_congr (h : P.smpOf sampler t ω = P.smpOf sampler' t ω') :
    P.update sampler t ω = P.update sampler' t ω' := by
  funext s A
  unfold update; rw [algrun_stepX_congr sampler sampler' t ω ω' h]
end congr
theorem algrun_smpOf_update [DecidableEq P.SIdx] (ω : P.Seed) (c : P.SIdx)
    (u : Fin (P.nsub c.1 c.2.1) → Fin (P.Kg (P.nsub c.1 c.2.1))) (t : ℕ) (htc : t < (c.1 : ℕ)) :
    P.smpOf P.randSampler t (Function.update ω c u) = P.smpOf P.randSampler t ω := by
  funext ℓ q k i
  unfold smpOf
  split_ifs with ht
  · unfold randSampler
    have hne : (⟨⟨t, ht⟩, ℓ, q, k⟩ : P.SIdx) ≠ c := by
      intro heq
      have : t = (c.1 : ℕ) := congrArg (fun c : P.SIdx => (c.1 : ℕ)) heq
      omega
    rw [Function.update_of_ne hne]
  · rfl
theorem algrun_st_update [DecidableEq P.SIdx] (f : E P.d → ℝ) (ω : P.Seed) (c : P.SIdx)
    (u : Fin (P.nsub c.1 c.2.1) → Fin (P.Kg (P.nsub c.1 c.2.1))) :
    ∀ t, t ≤ (c.1 : ℕ) →
      algrunSt P.randSampler f (Function.update ω c u) t = algrunSt P.randSampler f ω t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have hs := algrun_smpOf_update ω c u t (by omega)
    rw [algrunSt_succ, algrunSt_succ, ih (by omega),
      algrun_query_congr _ _ t _ _ hs, algrun_update_congr _ _ t _ _ hs]
def algrunBad (f : E P.d → ℝ) (c : P.SIdx) (s : St P) :
    Set (Fin (P.nsub c.1 c.2.1) → Fin (P.Kg (P.nsub c.1 c.2.1))) :=
  {u | P.WF c.1 s ∧ P.xi c.1 < |P.estR f c.1 s c.2.1 c.2.2.1 (fun j => (c.2.2.2 j : ℕ)) u -
      (f (P.pos s c.1 c.2.1 c.2.2.1 (fun j => (c.2.2.2 j : ℕ))) -
        f (P.par s c.1 c.2.1 c.2.2.1 (fun j => (c.2.2.2 j : ℕ))))|}
theorem algrun_theta_nonneg (hV : P.Valid) : 0 ≤ P.theta := by
  unfold theta
  exact div_nonneg hV.2.2.2.2.2.1.le (Nat.cast_nonneg _)
theorem algrun_card_theta (hV : P.Valid) : (Fintype.card P.SIdx : ℝ) * P.theta ≤ P.ρ := by
  unfold theta
  rcases Nat.eq_zero_or_pos (Fintype.card P.SIdx) with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]; exact hV.2.2.2.2.2.1.le
  · have : (0 : ℝ) < Fintype.card P.SIdx := by exact_mod_cast hpos
    rw [mul_div_cancel₀ _ this.ne']
open Classical in
theorem algrun_bad_count (hV : P.Valid) (hrand : P.rand = true) (f : E P.d → ℝ)
    (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f) (c : P.SIdx) :
    ((univ.filter (fun ω : P.Seed => ω c ∈ algrunBad f c (algrunSt P.randSampler f ω c.1))).card : ℝ)
      ≤ P.theta * Fintype.card P.Seed := by
  have := card_filter_coord_le
    (A := fun c : P.SIdx => Fin (P.nsub c.1 c.2.1) → Fin (P.Kg (P.nsub c.1 c.2.1))) c
    (fun ω => algrunSt P.randSampler f ω c.1) (fun ω a => algrun_st_update f ω c a _ le_rfl)
    (algrunBad f c) P.theta ?_
  · convert this
  · intro s
    by_cases hs : P.WF c.1 s
    · have h := rand_edge_count hV hrand f hf c.1 c.1.isLt s hs c.2.1 c.2.2.1 c.2.2.2
      convert h using 4
      simp only [algrunBad, Set.mem_ofPred_eq, hs, true_and]
    · have : univ.filter (fun a => a ∈ algrunBad f c s) = ∅ := by
        ext a; simp [algrunBad, hs]
      rw [this, card_empty, Nat.cast_zero]
      exact mul_nonneg (algrun_theta_nonneg hV) (Nat.cast_nonneg _)
theorem run_det (hV : P.Valid) (hrand : P.rand = false) (f : E P.d → ℝ)
    (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f) (hwf : P.WF 0 P.init) (hinv : P.Inv f 0 P.init) :
    P.Spec f ((P.machine P.detSampler).toBatchAlg.run (gradient f) ()) := by
  apply algrun_main hV f hf P.detSampler () hwf hinv
  intro t ht hs
  exact det_edgeAcc hV hrand f hf P.detSampler t ht () _ hs
open Classical in
theorem run_rand (hV : P.Valid) (hrand : P.rand = true) (f : E P.d → ℝ)
    (hf : HOTrap.HolderClass (P.m + 1) P.β P.L f) (hwf : P.WF 0 P.init) (hinv : P.Inv f 0 P.init) :
    ∃ G : Set P.Seed, (1 - P.ρ) * (Fintype.card P.Seed : ℝ) ≤ ((univ.filter (fun ω => ω ∈ G)).card : ℝ) ∧
      ∀ ω ∈ G, P.Spec f ((P.machine P.randSampler).toBatchAlg.run (gradient f) ω) := by
  obtain ⟨G, hG⟩ : ∃ G : Set P.Seed,
      G = {ω | ∀ c : P.SIdx, ω c ∉ algrunBad f c (algrunSt P.randSampler f ω c.1)} := ⟨_, rfl⟩
  refine ⟨G, ?_, ?_⟩
  · have hsub : univ.filter (fun ω => ¬ ω ∈ G) ⊆ univ.biUnion (fun c : P.SIdx =>
        univ.filter (fun ω : P.Seed => ω c ∈ algrunBad f c (algrunSt P.randSampler f ω c.1))) := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and, hG, Set.mem_ofPred_eq, not_forall, not_not] at hω
      obtain ⟨c, hc⟩ := hω
      exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨mem_univ _, hc⟩⟩
    have h1 : ((univ.filter (fun ω => ¬ ω ∈ G)).card : ℝ) ≤
        ∑ _c : P.SIdx, P.theta * Fintype.card P.Seed := by
      calc ((univ.filter (fun ω => ¬ ω ∈ G)).card : ℝ)
          ≤ ((univ.biUnion (fun c : P.SIdx => univ.filter (fun ω : P.Seed =>
              ω c ∈ algrunBad f c (algrunSt P.randSampler f ω c.1)))).card : ℝ) := by
            exact_mod_cast card_le_card hsub
        _ ≤ ∑ c : P.SIdx, ((univ.filter (fun ω : P.Seed =>
              ω c ∈ algrunBad f c (algrunSt P.randSampler f ω c.1))).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ _ := sum_le_sum fun c _ => algrun_bad_count hV hrand f hf c
    rw [sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 : (univ.filter (fun ω => ω ∈ G)).card + (univ.filter (fun ω => ¬ ω ∈ G)).card =
        Fintype.card P.Seed := by
      rw [card_filter_add_card_filter_not, card_univ]
    have h2' : ((univ.filter (fun ω => ω ∈ G)).card : ℝ) +
        ((univ.filter (fun ω => ¬ ω ∈ G)).card : ℝ) = Fintype.card P.Seed := by
      exact_mod_cast h2
    have h3 := mul_le_mul_of_nonneg_right (algrun_card_theta hV)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card P.Seed))
    have key : ∀ X Y N k θ ρ : ℝ, X + Y = N → Y ≤ k * (θ * N) → k * θ * N ≤ ρ * N →
        (1 - ρ) * N ≤ X := by
      intros; nlinarith
    exact key _ _ _ _ _ _ h2' h1 h3
  · intro ω hω
    rw [hG] at hω
    apply algrun_main hV f hf P.randSampler ω hwf hinv
    intro t ht hs ℓ q k
    rw [est_rand_eq hrand f t ht ω _ ℓ q k]
    by_contra hlt
    exact hω ⟨⟨t, ht⟩, ℓ, q, k⟩ ⟨hs, not_le.mp hlt⟩
end Par
end HT


