-- Prove2me | solution 1 for FoundationsRL.OnlineLearning.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:45:40.27433+00:00
-- url     : https://prove2.me/submissions/7326ad85-4cc7-4331-934a-e34d15932096

import Mathlib
import Definitions.hex_cc.hex_dc.Def_FoundationsRL_OnlineLearning_Protocol
import Definitions.hex_dd.hex_a2.Def_FoundationsRL_OnlineLearning_Losses
import Definitions.hex_7a.hex_28.Def_FoundationsRL_OnlineLearning_ExponentialWeights
import Definitions.hex_cf.hex_d8.Def_FoundationsRL_OnlineLearning_LogLossWeights
import Theorems.hex_a8.hex_68.Thm_FoundationsRL_OnlineLearning_eq_1_28
import Theorems.hex_bf.hex_ce.Thm_FoundationsRL_OnlineLearning_eq_1_29
import Theorems.hex_53.hex_6c.Thm_FoundationsRL_OnlineLearning_eq_1_33
import Theorems.hex_e8.hex_60.Thm_FoundationsRL_OnlineLearning_square_loss_exp_concave

namespace EWVIIIMain
open FoundationsRL.OnlineLearning

theorem ewDist_nonneg {X Y Y' : Type*} (ℓ : Y' → Y → ℝ) (F : Finset (X → Y')) (η : ℝ)
    (x : ℕ → X) (y : ℕ → Y) (t : ℕ) (f : X → Y') : 0 ≤ ewDist ℓ F η x y t f :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun g _ => (Real.exp_pos _).le)

theorem ewDist_sum {X Y Y' : Type*} (ℓ : Y' → Y → ℝ) (F : Finset (X → Y')) (hF : F.Nonempty)
    (η : ℝ) (x : ℕ → X) (y : ℕ → Y) (t : ℕ) : ∑ f ∈ F, ewDist ℓ F η x y t f = 1 := by
  simp only [ewDist, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun f _ => Real.exp_pos _) hF).ne'

/-- One-round change of the potential. -/
theorem pot_step {X Y Y' : Type*} (ℓ : Y' → Y → ℝ) (F : Finset (X → Y')) (hF : F.Nonempty)
    (η : ℝ) (x : ℕ → X) (y : ℕ → Y) (t : ℕ) :
    potential ℓ F η x y (t + 1) - potential ℓ F η x y t =
      -Real.log (∑ f ∈ F, ewDist ℓ F η x y t f * Real.exp (-η * ℓ (f (x t)) (y t))) := by
  set W := ∑ f ∈ F, ewWeight ℓ η x y t f with hWdef
  have hW : 0 < W := Finset.sum_pos (fun f _ => Real.exp_pos _) hF
  set S := ∑ f ∈ F, ewDist ℓ F η x y t f * Real.exp (-η * ℓ (f (x t)) (y t)) with hSdef
  have hS : 0 < S := Finset.sum_pos (fun f _ => mul_pos (div_pos (Real.exp_pos _) hW)
    (Real.exp_pos _)) hF
  have hsucc : ∀ f, ewWeight ℓ η x y (t + 1) f =
      ewWeight ℓ η x y t f * Real.exp (-η * ℓ (f (x t)) (y t)) := by
    intro f
    simp only [ewWeight, cumLoss, Finset.sum_range_succ, ← Real.exp_add]
    ring_nf
  have h1 : ∑ f ∈ F, ewWeight ℓ η x y (t + 1) f = W * S := by
    simp only [hsucc, hSdef, Finset.mul_sum, ewDist]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← hWdef]
    field_simp
  simp only [potential]
  rw [h1, Real.log_mul hW.ne' hS.ne', ← hWdef]
  ring

theorem potential_zero {X Y Y' : Type*} (F : Finset (X → Y')) (ℓ : Y' → Y → ℝ) (η : ℝ)
    (x : ℕ → X) (y : ℕ → Y) : potential ℓ F η x y 0 = -Real.log F.card := by
  simp [potential, ewWeight, cumLoss]

theorem potential_le {X Y Y' : Type*} (F : Finset (X → Y')) (ℓ : Y' → Y → ℝ) (η : ℝ)
    (x : ℕ → X) (y : ℕ → Y) (T : ℕ) (fstar : X → Y') (hfstar : fstar ∈ F) :
    potential ℓ F η x y T ≤ η * cumLoss ℓ (fun _ => fstar) x y T := by
  have h1 : ewWeight ℓ η x y T fstar ≤ ∑ f ∈ F, ewWeight ℓ η x y T f :=
    Finset.single_le_sum (f := fun f => ewWeight ℓ η x y T f)
      (fun f _ => (Real.exp_pos _).le) hfstar
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  simp only [potential]
  change Real.log (ewWeight ℓ η x y T fstar) ≤ _ at h2
  have : Real.log (ewWeight ℓ η x y T fstar) = -η * cumLoss ℓ (fun _ => fstar) x y T := by
    simp [ewWeight]
  linarith

/-- The benchmark over a finite nonempty class is attained. -/
theorem best_attained {X Y Y' : Type*} (ℓ : Y' → Y → ℝ) (F : Finset (X → Y')) (hF : F.Nonempty)
    (x : ℕ → X) (y : ℕ → Y) (T : ℕ) :
    ∃ fstar ∈ F, bestCumLoss ℓ (F : Set (X → Y')) x y T = cumLoss ℓ (fun _ => fstar) x y T := by
  obtain ⟨fs, hfs, hmin⟩ := Finset.exists_min_image F (fun f => cumLoss ℓ (fun _ => f) x y T) hF
  refine ⟨fs, hfs, le_antisymm ?_ ?_⟩
  · have hbdd : BddBelow (Set.range fun f : (F : Set (X → Y')) =>
        cumLoss ℓ (fun _ => (f : X → Y')) x y T) := by
      refine ⟨cumLoss ℓ (fun _ => fs) x y T, ?_⟩
      rintro _ ⟨f, rfl⟩
      exact hmin f f.2
    exact ciInf_le hbdd (⟨fs, hfs⟩ : (F : Set (X → Y')))
  · haveI : Nonempty (F : Set (X → Y')) := ⟨⟨fs, hfs⟩⟩
    exact le_ciInf fun f => hmin f f.2

/-- Rescaling the loss to `[0, 1]` rescales the learning rate. -/
theorem ewDist_rescale {X Y Y' : Type*} (ℓ : Y' → Y → ℝ) (F : Finset (X → Y')) (a b : ℝ)
    (hab : a < b) (η : ℝ) (x : ℕ → X) (y : ℕ → Y) (t : ℕ) :
    ewDist ℓ F (η / (b - a)) x y t = ewDist (fun p z => (ℓ p z - a) / (b - a)) F η x y t := by
  have hba : 0 < b - a := by linarith
  set c := Real.exp (η * t * a / (b - a)) with hc
  have hw : ∀ f, ewWeight (fun p z => (ℓ p z - a) / (b - a)) η x y t f =
      ewWeight ℓ (η / (b - a)) x y t f * c := by
    intro f
    simp only [ewWeight, cumLoss, hc, ← Real.exp_add]
    congr 1
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  funext f
  simp only [ewDist, hw, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

theorem coe_sum_range (g : ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ Finset.range n, ((g t : ℝ) : EReal)) = ((∑ t ∈ Finset.range n, g t : ℝ) : EReal) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, EReal.coe_add]

/-- Clause 1. -/
theorem clause1 {X Y Y' : Type*} (F : Finset (X → Y')) (hF : F.Nonempty) (ℓ : Y' → Y → ℝ)
    (a b : ℝ) (hab : a ≤ b) (hℓ : ∀ f ∈ F, ∀ x y, ℓ (f x) y ∈ Set.Icc a b) (T : ℕ)
    (x : ℕ → X) (y : ℕ → Y) :
    regretRandomized ℓ F (ewDist ℓ F (Real.sqrt (8 * Real.log F.card / T) / (b - a)) x y) x y T ≤
      (b - a) * Real.sqrt (T * Real.log F.card / 2) := by
  obtain ⟨fs, hfs, hbest⟩ := best_attained ℓ F hF x y T
  unfold regretRandomized
  rw [hbest]
  rcases hab.lt_or_eq with hab | hab
  · set ℓ' : Y' → Y → ℝ := fun p z => (ℓ p z - a) / (b - a) with hℓ'
    have hba : 0 < b - a := by linarith
    have hℓ'01 : ∀ f ∈ F, ∀ x y, ℓ' (f x) y ∈ Set.Icc (0 : ℝ) 1 := by
      intro f hf x y
      have := hℓ f hf x y
      simp only [hℓ', Set.mem_Icc]
      constructor
      · exact div_nonneg (by linarith [this.1]) hba.le
      · rw [div_le_one hba]; linarith [this.2]
    have h33 := FoundationsRL.OnlineLearning.eq_1_33 F hF ℓ' hℓ'01 x y T fs hfs
    have hresc := fun t => ewDist_rescale ℓ F a b hab (Real.sqrt (8 * Real.log F.card / T)) x y t
    simp only [hresc]
    set q := fun t => ewDist ℓ' F (Real.sqrt (8 * Real.log F.card / T)) x y t with hq
    have hq1 : ∀ t, ∑ f ∈ F, q t f = 1 := fun t => ewDist_sum ℓ' F hF _ x y t
    have key : ∀ t, (b - a) * (∑ f ∈ F, q t f * ℓ' (f (x t)) (y t) - ℓ' (fs (x t)) (y t)) =
        ∑ f ∈ F, q t f * ℓ (f (x t)) (y t) - ℓ (fs (x t)) (y t) := by
      intro t
      rw [mul_sub, Finset.mul_sum]
      have : ∀ f, (b - a) * (q t f * ℓ' (f (x t)) (y t)) =
          q t f * ℓ (f (x t)) (y t) - q t f * a := by
        intro f; simp only [hℓ']; field_simp
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1]
      simp only [hℓ']; field_simp; ring
    have : ∑ t ∈ Finset.range T, ∑ f ∈ F, q t f * ℓ (f (x t)) (y t) -
        cumLoss ℓ (fun _ => fs) x y T =
        (b - a) * ∑ t ∈ Finset.range T,
          (∑ f ∈ F, q t f * ℓ' (f (x t)) (y t) - ℓ' (fs (x t)) (y t)) := by
      rw [Finset.mul_sum]; simp_rw [key]
      rw [Finset.sum_sub_distrib]; rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left h33 hba.le
  · subst hab
    have hc : ∀ f ∈ F, ∀ x y, ℓ (f x) y = a := fun f hf x y =>
      le_antisymm (hℓ f hf x y).2 (hℓ f hf x y).1
    have : ∑ t ∈ Finset.range T, ∑ f ∈ F,
        ewDist ℓ F (Real.sqrt (8 * Real.log F.card / T) / (a - a)) x y t f * ℓ (f (x t)) (y t) -
        cumLoss ℓ (fun _ => fs) x y T = 0 := by
      unfold cumLoss
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Finset.sum_congr rfl fun f hf => by rw [hc f hf], ← Finset.sum_mul,
        ewDist_sum ℓ F hF, hc fs hfs]
      ring
    rw [this]; simp

/-- Clause 2. -/
theorem clause2 {X : Type*} (F : Finset (X → ℝ)) (hF : F.Nonempty)
    (hFr : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) (x : ℕ → X) (y : ℕ → ℝ)
    (hy : ∀ t, y t ∈ Set.Icc (0 : ℝ) 1) :
    regret squareLoss (F : Set (X → ℝ))
        (fun t => ewAveraged F (ewDist squareLoss F (1 / 2) x y t)) x y T ≤
      2 * Real.log F.card := by
  obtain ⟨fs, hfs, hbest⟩ := best_attained squareLoss F hF x y T
  unfold regret
  rw [hbest]
  set q := fun t => ewDist squareLoss F (1 / 2) x y t with hq
  have hround : ∀ t, (1 / 2) * squareLoss (ewAveraged F (q t) (x t)) (y t) ≤
      potential squareLoss F (1 / 2) x y (t + 1) - potential squareLoss F (1 / 2) x y t := by
    intro t
    rw [pot_step squareLoss F hF (1 / 2) x y t]
    have hJ := (FoundationsRL.OnlineLearning.square_loss_exp_concave (y t) (hy t)).le_map_sum (t := F) (w := q t)
      (p := fun f => f (x t)) (fun f _ => ewDist_nonneg _ _ _ _ _ _ _)
      (ewDist_sum _ _ hF _ _ _ _) (fun f hf => hFr f hf (x t))
    simp only [smul_eq_mul] at hJ
    have hav : ewAveraged F (q t) (x t) = ∑ f ∈ F, q t f * f (x t) := by
      simp [ewAveraged, Finset.sum_apply]
    rw [hav]
    have hS : 0 < ∑ f ∈ F, q t f * Real.exp (-(1 / 2) * squareLoss (f (x t)) (y t)) :=
      Finset.sum_pos (fun f _ => mul_pos (div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun g _ => Real.exp_pos _) hF)) (Real.exp_pos _)) hF
    have := Real.log_le_log hS hJ
    rw [Real.log_exp] at this
    simp only [hq] at this ⊢
    linarith
  have hsum : (1 / 2) * cumLoss squareLoss (fun t => ewAveraged F (q t)) x y T ≤
      potential squareLoss F (1 / 2) x y T - potential squareLoss F (1 / 2) x y 0 := by
    unfold cumLoss
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun t => potential squareLoss F (1 / 2) x y t)]
    exact Finset.sum_le_sum fun t _ => hround t
  have h0 := potential_zero F squareLoss (1 / 2) x y
  have hT := potential_le F squareLoss (1 / 2) x y T fs hfs
  simp only [hq] at hsum
  linarith

/-- Clause 3. -/
theorem clause3 {X Y : Type*} (F : Finset (X → Y → ℝ)) (hF : F.Nonempty)
    (hF0 : ∀ f ∈ F, ∀ x y, 0 ≤ f x y) (T : ℕ) (x : ℕ → X) (y : ℕ → Y) :
    cumLoss logLoss (fun t => ewAveraged F (logDist F x y t)) x y T ≤
      bestCumLoss logLoss (F : Set (X → Y → ℝ)) x y T + ((Real.log F.card : ℝ) : EReal) := by
  set W := fun t => ∑ f ∈ F, likelihood f x y t with hWdef
  have hWnn : ∀ t, 0 ≤ W t := fun t =>
    Finset.sum_nonneg fun f hf => Finset.prod_nonneg fun i _ => hF0 f hf _ _
  have hbest : logPotential F x y T ≤ bestCumLoss logLoss (F : Set (X → Y → ℝ)) x y T := by
    refine le_iInf fun f => ?_
    exact FoundationsRL.OnlineLearning.eq_1_29 F hF0 f f.2 x y T
  rcases (hWnn T).lt_or_eq with hT | hT
  · -- all earlier normalizers are positive
    have hpos : ∀ t ≤ T, 0 < W t := by
      intro t ht
      rcases (hWnn t).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz : ∀ f ∈ F, likelihood f x y t = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun f hf =>
            Finset.prod_nonneg fun i _ => hF0 f hf (x i) (y i))).1 h.symm
          exact this
        have : W T = 0 := by
          refine Finset.sum_eq_zero fun f hf => ?_
          simp only [likelihood]
          rw [← Finset.prod_range_mul_prod_Ico _ ht]
          have := hz f hf
          simp only [likelihood] at this
          rw [this, zero_mul]
        linarith
    have hpot : ∀ t ≤ T, logPotential F x y t = ((-Real.log (W t) : ℝ) : EReal) := by
      intro t ht
      simp only [logPotential, negLog, hWdef]
      rw [if_pos (hpos t ht)]
    have hstep : ∀ t ∈ Finset.range T,
        logLoss (ewAveraged F (logDist F x y t) (x t)) (y t) =
          (((-Real.log (W (t + 1))) - (-Real.log (W t)) : ℝ) : EReal) := by
      intro t ht
      have ht' := Finset.mem_range.1 ht
      rw [FoundationsRL.OnlineLearning.eq_1_28 F hF0 x y t (hpos t ht'.le),
        hpot (t + 1) ht', hpot t ht'.le, ← EReal.coe_sub]
    have hcum : cumLoss logLoss (fun t => ewAveraged F (logDist F x y t)) x y T =
        ((-Real.log (W T) : ℝ) : EReal) + ((Real.log F.card : ℝ) : EReal) := by
      unfold cumLoss
      rw [Finset.sum_congr rfl hstep, coe_sum_range,
        Finset.sum_range_sub (fun t => -Real.log (W t)), ← EReal.coe_add]
      congr 1
      simp [hWdef, likelihood]
    rw [hcum, ← hpot T le_rfl]
    exact add_le_add_left hbest _
  · have htop : logPotential F x y T = ⊤ := by
      simp only [logPotential, negLog]
      rw [if_neg]
      change ¬ 0 < W T
      rw [← hT]; exact lt_irrefl 0
    rw [htop, top_le_iff] at hbest
    rw [hbest, EReal.top_add_coe]
    exact le_top

end EWVIIIMain

open FoundationsRL.OnlineLearning in
theorem solution {X Y Y' : Type*} :
    (∀ (F : Finset (X → Y')) (_ : F.Nonempty) (ℓ : Y' → Y → ℝ) (a b : ℝ) (_ : a ≤ b)
        (_ : ∀ f ∈ F, ∀ x y, ℓ (f x) y ∈ Set.Icc a b) (T : ℕ) (x : ℕ → X) (y : ℕ → Y),
      regretRandomized ℓ F (ewDist ℓ F (Real.sqrt (8 * Real.log F.card / T) / (b - a)) x y) x y T ≤
        (b - a) * Real.sqrt (T * Real.log F.card / 2)) ∧
    (∀ (F : Finset (X → ℝ)) (_ : F.Nonempty) (_ : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
        (T : ℕ) (x : ℕ → X) (y : ℕ → ℝ) (_ : ∀ t, y t ∈ Set.Icc (0 : ℝ) 1),
      regret squareLoss (F : Set (X → ℝ))
          (fun t => ewAveraged F (ewDist squareLoss F (1 / 2) x y t)) x y T ≤
        2 * Real.log F.card) ∧
    (∀ (F : Finset (X → Y → ℝ)) (_ : F.Nonempty) (_ : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
        (T : ℕ) (x : ℕ → X) (y : ℕ → Y),
      cumLoss logLoss (fun t => ewAveraged F (logDist F x y t)) x y T ≤
        bestCumLoss logLoss (F : Set (X → Y → ℝ)) x y T + ((Real.log F.card : ℝ) : EReal)) :=
  ⟨fun F hF ℓ a b hab hℓ T x y => EWVIIIMain.clause1 F hF ℓ a b hab hℓ T x y,
   fun F hF hFr T x y hy => EWVIIIMain.clause2 F hF hFr T x y hy,
   fun F hF hF0 T x y => EWVIIIMain.clause3 F hF hF0 T x y⟩
