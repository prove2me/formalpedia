-- Prove2me | solution 1 for UninformedMG.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:25:39.768255+00:00
-- url     : https://prove2.me/submissions/be8836a9-86b0-43a1-b67c-4b1f37752920

import Mathlib
import Definitions.hex_d2.hex_d7.Def_UninformedMG_grid
import Definitions.hex_9b.hex_7b.Def_UninformedMG_Run
import Definitions.hex_cb.hex_09.Def_UninformedMG_potQ

section
namespace UninformedMG

namespace Dev.Common

open MeasureTheory

variable {H : ℕ} {G : Game H} {V : CandClass G} {K : ℕ} {lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {I : Interaction G K Ω P}

lemma run_joint (R : Run V lam I) (j : Fin (K + 1)) (ω : Ω) : IsJoint V (R.w j ω) (R.pi j ω) := by
  induction j using Fin.cases with
  | zero =>
    rw [R.init_w, R.init_pi]
    have h1 : (0:ℝ) < Fintype.card V.C := by exact_mod_cast Fintype.card_pos
    refine ⟨⟨fun _ => by unfold unifW; positivity, ?_⟩, fun h s v => ⟨fun _ => by
      unfold unifPi; positivity, ?_⟩⟩
    · unfold unifW
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self h1.ne']
    · have h2 : (0:ℝ) < Fintype.card (G.Act h) := by exact_mod_cast Fintype.card_pos
      unfold unifPi
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self h2.ne']
  | succ k => exact R.update_joint k ω

end Dev.Common

end UninformedMG
end

section
namespace UninformedMG

namespace Dev.B1

open GraphAlignment.Impossible MeasureTheory

lemma term_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    0 ≤ p * Real.log (p / r) - p + r ∧ (p * Real.log (p / r) - p + r = 0 → p = r) := by
  rcases hp.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, sub_zero, zero_add]
    exact ⟨hr.le, fun h => absurd h hr.ne'⟩
  · have hx : 0 < r / p := div_pos hr h
    have e : Real.log (p / r) = - Real.log (r / p) := by
      rw [← Real.log_inv, inv_div]
    have e2 : p * (r / p) = r := by field_simp
    constructor
    · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) h.le
      rw [e]
      linarith
    · intro hz
      by_contra hne
      have hx1 : r / p ≠ 1 := by
        intro h1
        rw [div_eq_one_iff_eq h.ne'] at h1
        exact hne h1.symm
      have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hx hx1) h
      rw [e] at hz
      linarith

lemma kl_nonneg' {ι : Type} [Fintype ι] (p r : ι → ℝ) (hp : p ∈ stdSimplex ℝ ι)
    (hr : r ∈ stdSimplex ℝ ι) (hr0 : ∀ i, 0 < r i) :
    0 ≤ kl p r ∧ (kl p r ≤ 0 → p = r) := by
  have e : kl p r = ∑ i, (p i * Real.log (p i / r i) - p i + r i) := by
    unfold kl
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hr.2]
    ring
  have hn : ∀ i ∈ Finset.univ, 0 ≤ p i * Real.log (p i / r i) - p i + r i :=
    fun i _ => (term_nonneg (hp.1 i) (hr0 i)).1
  refine ⟨e ▸ Finset.sum_nonneg hn, fun h => ?_⟩
  have h0 : ∑ i, (p i * Real.log (p i / r i) - p i + r i) = 0 :=
    le_antisymm (e ▸ h) (Finset.sum_nonneg hn)
  funext i
  exact (term_nonneg (hp.1 i) (hr0 i)).2
    ((Finset.sum_eq_zero_iff_of_nonneg hn).1 h0 i (Finset.mem_univ _))

variable {H : ℕ} {G : Game H} {V : CandClass G}

section

variable (lam : ℝ) (w : V.C → ℝ) (π : CPolicy V)
  (g : (h : Fin H) → G.St h.castSucc → V.C → G.Act h → ℝ)

noncomputable def Pv (v : V.C) : ℝ := ∏ h : Fin H, ∏ s, Mk V lam π g h s v

noncomputable def wnext : V.C → ℝ :=
  fun v => w v * Pv lam π g v ^ ((H : ℝ)⁻¹) / potQ V lam w π g

noncomputable def pinext : CPolicy V :=
  fun h s v a => π h s v a * Real.exp (-lam * g h s v a) / Mk V lam π g h s v

variable (hz : IsJoint V w π) (hw0 : ∀ v, 0 < w v) (hπ0 : ∀ h s v a, 0 < π h s v a)
include hπ0

lemma Mk_pos (h : Fin H) (s : G.St h.castSucc) (v : V.C) : 0 < Mk V lam π g h s v := by
  unfold Mk
  exact Finset.sum_pos (fun a _ => mul_pos (hπ0 h s v a) (Real.exp_pos _)) Finset.univ_nonempty

lemma Pv_pos (v : V.C) : 0 < Pv lam π g v :=
  Finset.prod_pos (fun h _ => Finset.prod_pos (fun s _ => Mk_pos lam π g hπ0 h s v))

include hw0

lemma potQ_pos : 0 < potQ V lam w π g := by
  unfold potQ
  exact Finset.sum_pos (fun v _ => mul_pos (hw0 v)
    (Real.rpow_pos_of_pos (Pv_pos lam π g hπ0 v) _)) Finset.univ_nonempty

lemma wnext_pos (v : V.C) : 0 < wnext lam w π g v :=
  div_pos (mul_pos (hw0 v) (Real.rpow_pos_of_pos (Pv_pos lam π g hπ0 v) _))
    (potQ_pos lam w π g hw0 hπ0)

lemma pinext_pos (h : Fin H) (s : G.St h.castSucc) (v : V.C) (a : G.Act h) :
    0 < pinext lam π g h s v a :=
  div_pos (mul_pos (hπ0 h s v a) (Real.exp_pos _)) (Mk_pos lam π g hπ0 h s v)

lemma next_joint : IsJoint V (wnext lam w π g) (pinext lam π g) := by
  refine ⟨⟨fun v => (wnext_pos lam w π g hw0 hπ0 v).le, ?_⟩,
    fun h s v => ⟨fun a => (pinext_pos lam w π g hw0 hπ0 h s v a).le, ?_⟩⟩
  · unfold wnext
    rw [← Finset.sum_div]
    exact div_self (potQ_pos lam w π g hw0 hπ0).ne'
  · unfold pinext
    rw [← Finset.sum_div]
    exact div_self (Mk_pos lam π g hπ0 h s v).ne'

lemma identity (hH : 0 < H) (u : V.C → ℝ) (ρ : CPolicy V) (hu : IsJoint V u ρ) :
    divRes V u ρ (wnext lam w π g) (pinext lam π g) =
      divRes V u ρ w π + (H : ℝ) * Real.log (potQ V lam w π g) + lam * pairing V u ρ g := by
  have hQ := potQ_pos lam w π g hw0 hπ0
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  set L : V.C → ℝ := fun v => ∑ h : Fin H, ∑ s, Real.log (Mk V lam π g h s v) with hL
  have hlogP : ∀ v, Real.log (Pv lam π g v) = L v := by
    intro v
    unfold Pv
    rw [Real.log_prod (fun h _ => (Finset.prod_pos (fun s _ => Mk_pos lam π g hπ0 h s v)).ne')]
    exact Finset.sum_congr rfl (fun h _ =>
      Real.log_prod (fun s _ => (Mk_pos lam π g hπ0 h s v).ne'))
  have h1 : (H : ℝ) * kl u (wnext lam w π g) =
      (H : ℝ) * kl u w - (∑ v, u v * L v) + (H : ℝ) * Real.log (potQ V lam w π g) := by
    have : kl u (wnext lam w π g) = ∑ v, (u v * Real.log (u v / w v) - (H : ℝ)⁻¹ * (u v * L v)
        + u v * Real.log (potQ V lam w π g)) := by
      unfold kl
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases h0 : u v = 0
      · simp [h0]
      have hP := Real.rpow_pos_of_pos (Pv_pos lam π g hπ0 v) ((H : ℝ)⁻¹)
      have e : Real.log (u v / wnext lam w π g v) =
          Real.log (u v / w v) - (H : ℝ)⁻¹ * L v + Real.log (potQ V lam w π g) := by
        unfold wnext
        rw [Real.log_div h0 (div_pos (mul_pos (hw0 v) hP) hQ).ne',
          Real.log_div (mul_pos (hw0 v) hP).ne' hQ.ne', Real.log_mul (hw0 v).ne' hP.ne',
          Real.log_rpow (Pv_pos lam π g hπ0 v), hlogP, Real.log_div h0 (hw0 v).ne']
        ring
      rw [e]
      ring
    rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hu.1.2, one_mul]
    unfold kl
    field_simp
  have h2 : ∀ (h : Fin H) (s : G.St h.castSucc) (v : V.C),
      kl (ρ h s v) (pinext lam π g h s v) =
        kl (ρ h s v) (π h s v) + Real.log (Mk V lam π g h s v) +
          lam * ∑ a, ρ h s v a * g h s v a := by
    intro h s v
    have hM := Mk_pos lam π g hπ0 h s v
    have : kl (ρ h s v) (pinext lam π g h s v) = ∑ a, (ρ h s v a * Real.log (ρ h s v a / π h s v a)
        + ρ h s v a * Real.log (Mk V lam π g h s v) + lam * (ρ h s v a * g h s v a)) := by
      unfold kl
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases h0 : ρ h s v a = 0
      · simp [h0]
      have e : Real.log (ρ h s v a / pinext lam π g h s v a) =
          Real.log (ρ h s v a / π h s v a) + Real.log (Mk V lam π g h s v) + lam * g h s v a := by
        unfold pinext
        have hpe := mul_pos (hπ0 h s v a) (Real.exp_pos (-lam * g h s v a))
        rw [Real.log_div h0 (div_pos hpe hM).ne', Real.log_div hpe.ne' hM.ne',
          Real.log_mul (hπ0 h s v a).ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_div h0 (hπ0 h s v a).ne']
        ring
      rw [e]
      ring
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, (hu.2 h s v).2,
      one_mul, ← Finset.mul_sum]
    rfl
  have h3 : ∑ h : Fin H, ∑ s, ∑ v, u v * kl (ρ h s v) (pinext lam π g h s v) =
      (∑ h : Fin H, ∑ s, ∑ v, u v * kl (ρ h s v) (π h s v)) + (∑ v, u v * L v) +
        lam * pairing V u ρ g := by
    have e1 : ∑ v, u v * L v = ∑ h : Fin H, ∑ s, ∑ v, u v * Real.log (Mk V lam π g h s v) := by
      simp only [hL, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [Finset.sum_comm]
    have e2 : lam * pairing V u ρ g =
        ∑ h : Fin H, ∑ s, ∑ v, u v * (lam * ∑ a, ρ h s v a * g h s v a) := by
      unfold pairing
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun s _ =>
        Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun a _ => by ring))))
    rw [e1, e2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun s _ =>
      Finset.sum_congr rfl (fun v _ => ?_)))
    rw [h2]
    ring
  unfold divRes
  rw [h1, h3]
  ring

end

end Dev.B1

open Dev.B1 Dev.Common GraphAlignment.Impossible MeasureTheory in
theorem chk_lemma_B_1 {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H) (A : ℕ)
    (hA : ∀ h, Fintype.card (G.Act h) ≤ A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (I : Interaction G K Ω P)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / (2 * (G.numStates : ℝ)))
    (R : Run (grid G K) lam I) (ω : Ω) (k : Fin K) :
    (∀ (j : Fin (K + 1)) v, 0 < R.w j ω v) ∧ (∀ (j : Fin (K + 1)) h s v a, 0 < R.pi j ω h s v a) ∧
    (∀ (w : (grid G K).C → ℝ) (π : CPolicy (grid G K)), IsJoint (grid G K) w π →
      divRes (grid G K) w π (R.w k.succ ω) (R.pi k.succ ω) -
          divRes (grid G K) w π (R.w k.castSucc ω) (R.pi k.castSucc ω) =
        (H : ℝ) * Real.log (potQ (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.g k ω)) +
          lam * pairing (grid G K) w π (R.g k ω)) ∧
    potQ (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.g k ω) ≤
      1 + (H : ℝ)⁻¹ * ∑ h : Fin H, ∑ v, R.w k.castSucc ω v *
        (Mk (grid G K) lam (R.pi k.castSucc ω) (R.g k ω) h (I.st k h.castSucc ω) v - 1) := by
  have hH0 : 0 < H := by omega
  -- the closed form of one update
  have step : ∀ k : Fin K, (∀ v, 0 < R.w k.castSucc ω v) →
      (∀ h s v a, 0 < R.pi k.castSucc ω h s v a) →
      R.w k.succ ω = wnext lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.g k ω) ∧
        R.pi k.succ ω = pinext lam (R.pi k.castSucc ω) (R.g k ω) := by
    intro k hw0 hπ0
    set w := R.w k.castSucc ω with hw
    set π := R.pi k.castSucc ω with hπ
    set g := R.g k ω with hg
    have hn := next_joint lam w π g hw0 hπ0
    have hmin := R.update_argmin k ω _ _ hn
    change omdObj (grid G K) lam w π g (R.w k.succ ω) (R.pi k.succ ω) ≤
      omdObj (grid G K) lam w π g (wnext lam w π g) (pinext lam π g) at hmin
    have hj := R.update_joint k ω
    set u := R.w k.succ ω with hu
    set ρ := R.pi k.succ ω with hρ
    have hobj : ∀ (u : (grid G K).C → ℝ) (ρ : CPolicy (grid G K)), IsJoint (grid G K) u ρ →
        omdObj (grid G K) lam w π g u ρ =
          divRes (grid G K) u ρ (wnext lam w π g) (pinext lam π g) -
            (H : ℝ) * Real.log (potQ (grid G K) lam w π g) := by
      intro u ρ h
      rw [identity lam w π g hw0 hπ0 hH0 u ρ h]
      unfold omdObj
      ring
    rw [hobj u ρ hj, hobj _ _ hn] at hmin
    have hself : divRes (grid G K) (wnext lam w π g) (pinext lam π g) (wnext lam w π g)
        (pinext lam π g) = 0 := by
      have hk : ∀ {ι : Type} [Fintype ι] (p : ι → ℝ), (∀ i, 0 < p i) → kl p p = 0 := by
        intro ι _ p hp
        unfold kl
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [div_self (hp i).ne', Real.log_one, mul_zero]
      unfold divRes
      rw [hk _ (wnext_pos lam w π g hw0 hπ0), mul_zero, zero_add]
      refine Finset.sum_eq_zero (fun h _ => Finset.sum_eq_zero (fun s _ =>
        Finset.sum_eq_zero (fun v _ => ?_)))
      rw [hk _ (pinext_pos lam w π g hw0 hπ0 h s v), mul_zero]
    rw [hself] at hmin
    have hD : divRes (grid G K) u ρ (wnext lam w π g) (pinext lam π g) ≤ 0 := by linarith
    have k1 := kl_nonneg' u _ hj.1 hn.1 (wnext_pos lam w π g hw0 hπ0)
    have k2 : ∀ h s v, 0 ≤ u v * kl (ρ h s v) (pinext lam π g h s v) := fun h s v =>
      mul_nonneg (hj.1.1 v) (kl_nonneg' _ _ (hj.2 h s v) (hn.2 h s v)
        (pinext_pos lam w π g hw0 hπ0 h s v)).1
    have hsum : 0 ≤ ∑ h : Fin H, ∑ s, ∑ v, u v * kl (ρ h s v) (pinext lam π g h s v) :=
      Finset.sum_nonneg (fun h _ => Finset.sum_nonneg (fun s _ =>
        Finset.sum_nonneg (fun v _ => k2 h s v)))
    unfold divRes at hD
    have hHr : (0:ℝ) < H := by exact_mod_cast hH0
    have hk1 : kl u (wnext lam w π g) ≤ 0 := by
      by_contra h
      have := mul_pos hHr (not_le.1 h)
      linarith
    have hue : u = wnext lam w π g := k1.2 hk1
    refine ⟨hue, ?_⟩
    have hS : ∑ h : Fin H, ∑ s, ∑ v, u v * kl (ρ h s v) (pinext lam π g h s v) = 0 := by
      refine le_antisymm ?_ hsum
      have := mul_nonneg hHr.le k1.1
      linarith
    funext h s v
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => Finset.sum_nonneg (fun s _ =>
        Finset.sum_nonneg (fun v _ => k2 h s v)))).1 hS h (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ =>
        Finset.sum_nonneg (fun v _ => k2 h s v))).1 h1 s (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => k2 h s v)).1 h2 v (Finset.mem_univ _)
    have hup : 0 < u v := by
      rw [hue]
      exact wnext_pos lam w π g hw0 hπ0 v
    have h4 : kl (ρ h s v) (pinext lam π g h s v) = 0 :=
      (mul_eq_zero.1 h3).resolve_left hup.ne'
    exact (kl_nonneg' _ _ (hj.2 h s v) (hn.2 h s v)
      (pinext_pos lam w π g hw0 hπ0 h s v)).2 h4.le
  have pos : ∀ j : Fin (K + 1), (∀ v, 0 < R.w j ω v) ∧ ∀ h s v a, 0 < R.pi j ω h s v a := by
    intro j
    induction j using Fin.induction with
    | zero =>
      rw [R.init_w, R.init_pi]
      have h1 : (0:ℝ) < Fintype.card (grid G K).C := by exact_mod_cast Fintype.card_pos
      refine ⟨fun _ => by unfold unifW; positivity, fun h _ _ _ => ?_⟩
      have h2 : (0:ℝ) < Fintype.card (G.Act h) := by exact_mod_cast Fintype.card_pos
      unfold unifPi; positivity
    | succ i ih =>
      obtain ⟨e1, e2⟩ := step i ih.1 ih.2
      rw [e1, e2]
      exact ⟨wnext_pos lam _ _ _ ih.1 ih.2, pinext_pos lam _ _ _ ih.1 ih.2⟩
  have hw0 := (pos k.castSucc).1
  have hπ0 := (pos k.castSucc).2
  refine ⟨fun j => (pos j).1, fun j => (pos j).2, fun u ρ hu => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := step k hw0 hπ0
    rw [e1, e2, identity lam _ _ _ hw0 hπ0 hH0 u ρ hu]
    ring
  · set w := R.w k.castSucc ω with hw
    set π := R.pi k.castSucc ω with hπ
    set g := R.g k ω with hg
    have hj := run_joint R k.castSucc ω
    rw [← hw, ← hπ] at hj
    have hM1 : ∀ (h : Fin H) (s : G.St h.castSucc) v, s ≠ I.st k h.castSucc ω →
        Mk (grid G K) lam π g h s v = 1 := by
      intro h s v hs
      have : ∀ a, g h s v a = 0 := by
        intro a
        have hs' : ¬ (I.traj k ω).st h.castSucc = s := fun h => hs h.symm
        simp only [hg, Run.g, gEst, if_neg hs', mul_zero, zero_div, zero_mul]
      unfold Mk
      simp only [this, mul_zero, Real.exp_zero, mul_one]
      exact (hj.2 h s v).2
    have hprod : ∀ v, (∏ h : Fin H, ∏ s, Mk (grid G K) lam π g h s v)
        = ∏ h : Fin H, Mk (grid G K) lam π g h (I.st k h.castSucc ω) v := by
      intro v
      refine Finset.prod_congr rfl (fun h _ => ?_)
      exact Finset.prod_eq_single _ (fun s _ hs => hM1 h s v hs) (by simp)
    have hHr : (0:ℝ) < H := by exact_mod_cast hH0
    have hsumH : ∑ _h : Fin H, (H:ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hHr.ne']
    have hAG : ∀ v, (∏ h : Fin H, ∏ s, Mk (grid G K) lam π g h s v) ^ ((H : ℝ)⁻¹) ≤
        ∑ h : Fin H, (H:ℝ)⁻¹ * Mk (grid G K) lam π g h (I.st k h.castSucc ω) v := by
      intro v
      rw [hprod, ← Real.finsetProd_rpow _ _ (fun h _ => (Mk_pos lam π g hπ0 _ _ _).le)]
      exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun _ _ => by positivity) hsumH
        (fun h _ => (Mk_pos lam π g hπ0 _ _ _).le)
    have h1 : potQ (grid G K) lam w π g ≤ ∑ v, w v *
        ∑ h : Fin H, (H:ℝ)⁻¹ * Mk (grid G K) lam π g h (I.st k h.castSucc ω) v :=
      Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hAG v) (hw0 v).le)
    refine le_trans h1 (le_of_eq ?_)
    have e : ∀ h : Fin H, ∑ v, w v * (Mk (grid G K) lam π g h (I.st k h.castSucc ω) v - 1)
        = (∑ v, w v * Mk (grid G K) lam π g h (I.st k h.castSucc ω) v) - 1 := by
      intro h
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hj.1.2]
    rw [Finset.sum_congr rfl (fun h _ => e h), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hHr.ne',
      add_sub_cancel]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun v _ => by ring))

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_lemma_B_1 := @UninformedMG.chk_lemma_B_1
