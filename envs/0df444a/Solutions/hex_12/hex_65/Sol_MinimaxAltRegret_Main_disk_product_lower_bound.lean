-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_product_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:28.243825+00:00
-- url     : https://prove2.me/submissions/3c50488a-eb67-460c-ab2d-ce0ed8e70322

import Mathlib
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.E1prod

open MinimaxAltRegret.Main

lemma regret_eq_add {A : Type} (X : Set A) (hX : X.Nonempty) (T : ℕ) (f : ℕ → A → ℝ)
    (x : ℕ → A) (hf : ∀ t < T, ∀ u ∈ X, 0 ≤ f t u) :
    alternatingRegret X T f x = (∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)))) +
      sSup ((fun u => -(2 * ∑ t ∈ Finset.range T, f t u)) '' X) := by
  unfold alternatingRegret
  set a := ∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)))
  set g := fun u => -(2 * ∑ t ∈ Finset.range T, f t u)
  have hfun : (fun u => ∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)) - 2 * f t u))
      = fun u => a + g u := by
    funext u; simp only [a, g, Finset.sum_sub_distrib, Finset.mul_sum]; ring
  rw [hfun]
  have hbdd : BddAbove (g '' X) := ⟨0, by
    rintro _ ⟨u, hu, rfl⟩
    have := Finset.sum_nonneg (fun t ht => hf t (Finset.mem_range.1 ht) u hu)
    simp only [g]; linarith⟩
  have hbdd2 : BddAbove ((fun u => a + g u) '' X) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨a + M, by rintro _ ⟨u, hu, rfl⟩; have := hM ⟨u, hu, rfl⟩; simp only; linarith⟩
  apply le_antisymm
  · apply csSup_le (hX.image _)
    rintro _ ⟨u, hu, rfl⟩
    have := le_csSup hbdd ⟨u, hu, rfl⟩
    simp only; linarith
  · have : sSup (g '' X) ≤ sSup ((fun u => a + g u) '' X) - a := by
      apply csSup_le (hX.image g)
      rintro _ ⟨u, hu, rfl⟩
      have := le_csSup hbdd2 ⟨u, hu, rfl⟩
      simp only at this ⊢; linarith
    linarith

lemma regret_congr {A : Type} (X : Set A) (T : ℕ) (f : ℕ → A → ℝ) (x x' : ℕ → A)
    (h : ∀ s ≤ T, x s = x' s) : alternatingRegret X T f x = alternatingRegret X T f x' := by
  unfold alternatingRegret
  have : (fun u => ∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)) - 2 * f t u)) =
      (fun u => ∑ t ∈ Finset.range T, (f t (x' t) + f t (x' (t+1)) - 2 * f t u)) := by
    funext u
    apply Finset.sum_congr rfl
    intro t ht; rw [Finset.mem_range] at ht
    rw [h t ht.le, h (t+1) ht]
  rw [this]

lemma response_congr {A L Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    (learner : HistoryLearner A L Ω) (f f' : ℕ → L) (t : ℕ) (h : ∀ i < t, f i = f' i) :
    response learner f t = response learner f' t := by
  funext ω; unfold response; congr 1; funext i; exact h i i.isLt

lemma sum_blocks (m H T : ℕ) (hT : m * H ≤ T) (φ : ℕ → ℝ)
    (hz : ∀ t, m * H ≤ t → t < T → φ t = 0) :
    ∑ t ∈ Finset.range T, φ t = ∑ k ∈ Finset.range m, ∑ s ∈ Finset.range H, φ (k * H + s) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range r, φ (m * H + x) = 0 :=
    Finset.sum_eq_zero fun x hx => hz _ (by omega) (by simp at hx; omega)
  rw [this, add_zero]
  clear hz this hT
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma continuous_coordinate (d k : ℕ) : Continuous (fun x : Point d => coordinate x k) := by
  unfold coordinate; split_ifs <;> fun_prop

lemma coordinate_comb (d k : ℕ) (a b : ℝ) (x y : Point d) :
    coordinate (a • x + b • y) k = a * coordinate x k + b * coordinate y k := by
  unfold coordinate; split_ifs <;> simp

def diskProd (d : ℕ) : Set (Point d) :=
  {x | (∀ k < d/2, (coordinate x (2*k))^2 + (coordinate x (2*k+1))^2 ≤ 1) ∧
      (d % 2 = 1 → |coordinate x (d-1)| ≤ 1)}

lemma abs_comb_le (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |a * u + b * v| ≤ 1 := by
  calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

lemma convex_diskProd (d : ℕ) : Convex ℝ (diskProd d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k hk => ?_, fun hd => ?_⟩
  · rw [coordinate_comb, coordinate_comb]
    have h1 := hx.1 k hk; have h2 := hy.1 k hk
    set x0 := coordinate x (2*k); set x1 := coordinate x (2*k+1)
    set y0 := coordinate y (2*k); set y1 := coordinate y (2*k+1)
    have hb' : b = 1 - a := by linarith
    subst hb'
    have key : (a * x0 + (1-a) * y0)^2 + (a * x1 + (1-a) * y1)^2 =
        a * (x0^2 + x1^2) + (1-a) * (y0^2+y1^2) - a*(1-a)*((x0-y0)^2 + (x1-y1)^2) := by ring
    rw [key]
    have : 0 ≤ a*(1-a)*((x0-y0)^2 + (x1-y1)^2) := by positivity
    nlinarith
  · rw [coordinate_comb]
    exact abs_comb_le a b _ _ ha hb hab (hx.2 hd) (hy.2 hd)

/-- The coordinate pair `(x_{2k}, x_{2k+1})` as a point of the plane. -/
def proj {d : ℕ} (k : ℕ) (x : Point d) : Point 2 := !₂[coordinate x (2*k), coordinate x (2*k+1)]

lemma continuous_proj (d k : ℕ) : Continuous (proj (d := d) k) := by
  unfold proj
  have := continuous_coordinate d (2*k); have := continuous_coordinate d (2*k+1)
  fun_prop

lemma norm_proj_sq (d k : ℕ) (x : Point d) :
    ‖proj k x‖^2 = (coordinate x (2*k))^2 + (coordinate x (2*k+1))^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [proj, Fin.sum_univ_two]

lemma proj_comb (d k : ℕ) (a b : ℝ) (x y : Point d) :
    proj k (a • x + b • y) = a • proj k x + b • proj k y := by
  ext i; fin_cases i <;> simp [proj, coordinate] <;> split_ifs <;> simp

lemma proj_mem (d k : ℕ) (x : Point d) (hx : x ∈ diskProd d) (hk : k < d/2) :
    proj k x ∈ unitDisk := by
  show ‖proj k x‖ ≤ 1
  have h := hx.1 k hk
  rw [← norm_proj_sq] at h
  nlinarith [norm_nonneg (proj k x)]

lemma unitDisk_eq : unitDisk = Metric.closedBall (0 : Point 2) 1 := by
  ext x; simp [unitDisk]

/-- Block-structured losses: block `k` (rounds `kH,…,kH+H-1`) plays `g (J k)` on the pair
`(x_{2k},x_{2k+1})`; later rounds have zero loss. -/
def blockLoss {d N : ℕ} (m H : ℕ) (g : Fin N → ℕ → Point 2 → ℝ) (J : ℕ → Fin N) (t : ℕ) :
    Point d → ℝ :=
  if t < m * H then fun x => g (J (t / H)) (t % H) (proj (t / H) x) else 0

lemma blockLoss_congr {d N : ℕ} (m H : ℕ) (g : Fin N → ℕ → Point 2 → ℝ) (J J' : ℕ → Fin N)
    (t : ℕ) (h : J (t / H) = J' (t / H)) :
    blockLoss (d := d) m H g J t = blockLoss m H g J' t := by
  unfold blockLoss; rw [h]

lemma blockLoss_block {d N : ℕ} (m H : ℕ) (g : Fin N → ℕ → Point 2 → ℝ) (J : ℕ → Fin N)
    (k s : ℕ) (hk : k < m) (hs : s < H) :
    blockLoss (d := d) m H g J (k * H + s) = fun x => g (J k) s (proj k x) := by
  have h1 : (k * H + s) / H = k := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have h2 : (k * H + s) % H = s := by
    have := Nat.mod_add_div (k * H + s) H
    rw [h1] at this; nlinarith
  have h3 : k * H + s < m * H := by nlinarith
  unfold blockLoss; rw [if_pos h3, h1, h2]

/-- The disk learner simulating `learner` on block `k`. -/
def diskLearner {d N : ℕ} {Ω : Type} [MeasurableSpace Ω] (m H : ℕ)
    (g : Fin N → ℕ → Point 2 → ℝ) (J : ℕ → Fin N) (k : ℕ) (hk : k < d / 2)
    (learner : HistoryLearner (diskProd d) (Point d → ℝ) Ω) :
    HistoryLearner unitDisk (Point 2 → ℝ) Ω where
  choose s h ω := ⟨proj k (learner.choose (k * H + s) (fun i =>
      if hi : (i : ℕ) < k * H then blockLoss m H g J i
      else fun x => h ⟨(i : ℕ) - k * H, by have := i.isLt; omega⟩ (proj k x)) ω).val,
    proj_mem d k _ (Subtype.property _) hk⟩
  measurable_choose s h := by
    apply Measurable.subtype_mk
    exact (continuous_proj d k).measurable.comp
      (measurable_subtype_coe.comp (learner.measurable_choose _ _))

theorem main (c : ℝ)
    (hdisk : ∀ H : ℕ, 5 ≤ H →
      ∃ (N : ℕ) (env : FiniteEnvironment (Point 2 → ℝ) N), 0 < N ∧
        (∀ j, continuousLosses01 unitDisk H (env.sequence j)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (learner : HistoryLearner unitDisk (Point 2 → ℝ) Ω),
          (∀ j, Integrable (fun ω => alternatingRegret unitDisk H (env.sequence j)
            (fun t => (response learner (env.sequence j) t ω).val)) μ) ∧
          c * Real.log (H : ℝ) ≤
            ∑ j, env.weight j * ∫ ω, alternatingRegret unitDisk H (env.sequence j)
              (fun t => (response learner (env.sequence j) t ω).val) ∂μ) :
    ∀ (d T : ℕ), 2 ≤ d → 5 * (d / 2) ≤ T → ∀ X : Set (Point d),
      X = {x | (∀ k < d/2, (coordinate x (2*k))^2 + (coordinate x (2*k+1))^2 ≤ 1) ∧
        (d % 2 = 1 → |coordinate x (d-1)| ≤ 1)} →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (learner : HistoryLearner X (Point d → ℝ) Ω),
        ∃ f : ℕ → Point d → ℝ, continuousLosses01 X T f ∧
          Integrable (fun ω => alternatingRegret X T f
            (fun t => (response learner f t ω).val)) μ ∧
          ((d / 2 : ℕ) : ℝ) * (c * Real.log ((T / (d / 2) : ℕ) : ℝ)) ≤
            ∫ ω, alternatingRegret X T f (fun t => (response learner f t ω).val) ∂μ := by
  intro d T hd hT X hX Ω _ μ _ learner
  change X = diskProd d at hX
  subst hX
  set m := d / 2 with hm
  set H := T / m with hHdef
  have hm1 : 1 ≤ m := by omega
  have hH : 5 ≤ H := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [Nat.mul_comm 5 m])
  have hmH : m * H ≤ T := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self T m
  obtain ⟨N, env, hN, hcont, hlearn⟩ := hdisk H hH
  set g := env.sequence
  -- notation for the X-learner's actions
  have hresp_meas : ∀ (f : ℕ → Point d → ℝ) t,
      Measurable (fun ω => (response learner f t ω).val) := fun f t =>
    measurable_subtype_coe.comp (learner.measurable_choose _ _)
  -- block regrets
  let RD : (ℕ → Fin N) → ℕ → Ω → ℝ := fun J k ω =>
    alternatingRegret unitDisk H (g (J k))
      (fun s => proj k (response learner (blockLoss m H g J) (k * H + s) ω).val)
  -- identity with the disk learner
  have hident : ∀ (J : ℕ → Fin N) k (hk : k < m) (j : Fin N),
      RD (Function.update J k j) k = fun ω => alternatingRegret unitDisk H (g j)
        (fun s => (response (diskLearner m H g J k hk learner) (g j) s ω).val) := by
    intro J k hk j
    funext ω
    simp only [RD, Function.update_self]
    apply regret_congr
    intro s hs
    simp only [response, diskLearner]
    congr 3
    funext i
    split_ifs with hi
    · apply blockLoss_congr
      have : (i : ℕ) / H < k := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
      rw [Function.update_of_ne (by omega)]
    · have hi2 : (i : ℕ) < k * H + s := i.isLt
      have hsH : (i : ℕ) - k * H < H := by omega
      have := blockLoss_block (d := d) m H g (Function.update J k j) k ((i : ℕ) - k * H) hk hsH
      rw [show k * H + ((i : ℕ) - k * H) = (i : ℕ) by omega, Function.update_self] at this
      exact this
  have hagree : ∀ (J : ℕ → Fin N) k (j : Fin N) k', k' < k →
      RD (Function.update J k j) k' = RD J k' := by
    intro J k j k' hk'
    funext ω
    simp only [RD]
    rw [Function.update_of_ne (by omega)]
    apply regret_congr
    intro s hs
    rw [response_congr learner (blockLoss m H g (Function.update J k j)) (blockLoss m H g J)]
    intro i hi
    apply blockLoss_congr
    have : i < k * H := by nlinarith
    have : i / H < k := (Nat.div_lt_iff_lt_mul (by omega)).2 this
    rw [Function.update_of_ne (by omega)]
  -- greedy choice of the block environments
  have claim : ∀ k ≤ m, ∃ J : ℕ → Fin N, ∀ k' < k,
      Integrable (RD J k') μ ∧ c * Real.log (H : ℝ) ≤ ∫ ω, RD J k' ω ∂μ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => ⟨0, hN⟩, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨J, hJ⟩ := ih (by omega)
      have hkm : k < m := by omega
      obtain ⟨hint, hlow⟩ := hlearn Ω μ (diskLearner m H g J k hkm learner)
      set a : Fin N → ℝ := fun j => ∫ ω, alternatingRegret unitDisk H (g j)
        (fun s => (response (diskLearner m H g J k hkm learner) (g j) s ω).val) ∂μ
      obtain ⟨jstar, -, hjstar⟩ := Finset.exists_max_image Finset.univ a
        ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      have havg : ∑ j, env.weight j * a j ≤ a jstar := by
        calc ∑ j, env.weight j * a j ≤ ∑ j, env.weight j * a jstar :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hjstar j (Finset.mem_univ _)) (env.nonnegative j)
          _ = a jstar := by rw [← Finset.sum_mul, env.mass_one, one_mul]
      refine ⟨Function.update J k jstar, fun k' hk' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | hk'
      · rw [hagree J k jstar k' hk']; exact hJ k' hk'
      · subst hk'
        rw [hident J k' hkm jstar]
        exact ⟨hint jstar, le_trans hlow havg⟩
  obtain ⟨J, hJ⟩ := claim m le_rfl
  set f : ℕ → Point d → ℝ := blockLoss m H g J with hfdef
  have hfblock : ∀ k < m, ∀ s < H, f (k * H + s) = fun x => g (J k) s (proj k x) :=
    fun k hk s hs => blockLoss_block m H g J k s hk hs
  have hfzero : ∀ t, m * H ≤ t → f t = 0 := by
    intro t ht; simp only [f, blockLoss]; rw [if_neg (by omega)]
  -- losses are admissible
  have hf01 : ∀ t, ∀ x ∈ diskProd d, f t x ∈ Set.Icc (0 : ℝ) 1 := by
    intro t x hx
    by_cases ht : t < m * H
    · have hk : t / H < m := (Nat.div_lt_iff_lt_mul (by omega)).2 ht
      have hs : t % H < H := Nat.mod_lt _ (by omega)
      simp only [f, blockLoss, if_pos ht]
      exact ((hcont (J (t / H))) (t % H) hs).2.2 _ (proj_mem d _ x hx hk)
    · rw [hfzero t (by omega)]; simp
  have hfadm : continuousLosses01 (diskProd d) T f := by
    intro t _
    refine ⟨?_, ?_, hf01 t⟩
    · by_cases ht : t < m * H
      · have hk : t / H < m := (Nat.div_lt_iff_lt_mul (by omega)).2 ht
        have hs : t % H < H := Nat.mod_lt _ (by omega)
        simp only [f, blockLoss, if_pos ht]
        exact ((hcont (J (t / H))) (t % H) hs).1.comp (continuous_proj d _).continuousOn
          (fun x hx => proj_mem d _ x hx hk)
      · rw [hfzero t (by omega)]; exact continuousOn_const
    · by_cases ht : t < m * H
      · have hk : t / H < m := (Nat.div_lt_iff_lt_mul (by omega)).2 ht
        have hs : t % H < H := Nat.mod_lt _ (by omega)
        have hconv := ((hcont (J (t / H))) (t % H) hs).2.1
        simp only [f, blockLoss, if_pos ht]
        refine ⟨convex_diskProd d, fun x hx y hy a b ha hb hab => ?_⟩
        simp only [smul_eq_mul]
        rw [proj_comb]
        exact hconv.2 (proj_mem d _ x hx hk) (proj_mem d _ y hy hk) ha hb hab
      · rw [hfzero t (by omega)]; exact convexOn_const 0 (convex_diskProd d)
  have hne : (diskProd d).Nonempty := ⟨0, fun k _ => by simp [coordinate], fun _ => by
    simp [coordinate]⟩
  have hfnn : ∀ t < T, ∀ u ∈ diskProd d, 0 ≤ f t u := fun t _ u hu => (hf01 t u hu).1
  -- constants of the block regrets and of the full regret
  let G : ℕ → Point 2 → ℝ := fun k z => ∑ s ∈ Finset.range H, g (J k) s z
  let Ck : ℕ → ℝ := fun k => sSup ((fun z => -(2 * G k z)) '' unitDisk)
  set CX := sSup ((fun u => -(2 * ∑ t ∈ Finset.range T, f t u)) '' diskProd d)
  have hdisk_ne : unitDisk.Nonempty := ⟨0, by simp [unitDisk]⟩
  have hgnn : ∀ k, ∀ s < H, ∀ z ∈ unitDisk, 0 ≤ g (J k) s z :=
    fun k s hs z hz => ((hcont (J k)) s hs).2.2 z hz |>.1
  have hRD : ∀ k, ∀ ω, RD J k ω =
      (∑ s ∈ Finset.range H, (g (J k) s (proj k (response learner f (k * H + s) ω).val) +
        g (J k) s (proj k (response learner f (k * H + (s+1)) ω).val))) + Ck k := by
    intro k ω
    exact regret_eq_add unitDisk hdisk_ne H (g (J k)) _ (fun s hs z hz => hgnn k s hs z hz)
  -- minimizers on each disk
  have hmin : ∀ k, ∃ z ∈ unitDisk, IsMinOn (G k) unitDisk z := by
    intro k
    apply IsCompact.exists_isMinOn (by rw [unitDisk_eq]; exact isCompact_closedBall _ _)
      hdisk_ne
    exact continuousOn_finsetSum _ fun s hs =>
      ((hcont (J k)) s (Finset.mem_range.1 hs)).1
  choose zstar hzmem hzmin using hmin
  have hCk : ∀ k, Ck k ≤ -(2 * G k (zstar k)) := by
    intro k
    apply csSup_le (hdisk_ne.image _)
    rintro _ ⟨z, hz, rfl⟩
    have := hzmin k hz
    simp only [Set.mem_ofPred_eq] at this
    simp only; linarith
  -- the comparator assembled from the block minimizers
  set ustar : Point d := WithLp.toLp 2 (fun i : Fin d =>
    if (i : ℕ) / 2 < m then zstar ((i : ℕ) / 2) ⟨(i : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    else 0)
  have hproj_ustar : ∀ k < m, proj k ustar = zstar k := by
    intro k hk
    have h1 : 2 * k < d := by omega
    have h2 : 2 * k + 1 < d := by omega
    ext i; fin_cases i
    · simp [proj, coordinate, h1, ustar, hk]
    · have e1 : (2 * k + 1) / 2 = k := by omega
      have e2 : (2 * k + 1) % 2 = 1 := by omega
      simp [proj, coordinate, h2, ustar, e1, e2, hk]
  have hustar : ustar ∈ diskProd d := by
    refine ⟨fun k hk => ?_, fun hodd => ?_⟩
    · rw [← norm_proj_sq, hproj_ustar k hk]
      have := hzmem k
      simp only [unitDisk, Set.mem_ofPred_eq] at this
      nlinarith [norm_nonneg (zstar k)]
    · have h1 : d - 1 < d := by omega
      have e : (d - 1) / 2 = m := by omega
      simp [coordinate, h1, ustar, e]
  have hsum_ustar : ∑ t ∈ Finset.range T, f t ustar =
      ∑ k ∈ Finset.range m, G k (zstar k) := by
    rw [sum_blocks m H T hmH (fun t => f t ustar) (fun t ht _ => by rw [hfzero t ht]; rfl)]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro s hs
    rw [hfblock k (Finset.mem_range.1 hk) s (Finset.mem_range.1 hs)]
    dsimp only
    rw [hproj_ustar k (Finset.mem_range.1 hk)]
  have hCX : ∑ k ∈ Finset.range m, Ck k ≤ CX := by
    have hbdd : BddAbove ((fun u => -(2 * ∑ t ∈ Finset.range T, f t u)) '' diskProd d) :=
      ⟨0, by
        rintro _ ⟨u, hu, rfl⟩
        have := Finset.sum_nonneg (fun t ht => hfnn t (Finset.mem_range.1 ht) u hu)
        simp only; linarith⟩
    have h1 := le_csSup hbdd ⟨ustar, hustar, rfl⟩
    simp only [hsum_ustar] at h1
    calc ∑ k ∈ Finset.range m, Ck k ≤ ∑ k ∈ Finset.range m, -(2 * G k (zstar k)) :=
          Finset.sum_le_sum fun k _ => hCk k
      _ = -(2 * ∑ k ∈ Finset.range m, G k (zstar k)) := by
          rw [Finset.mul_sum, Finset.sum_neg_distrib]
      _ ≤ CX := h1
  -- decomposition of the full regret
  have hRX : ∀ ω, alternatingRegret (diskProd d) T f (fun t => (response learner f t ω).val) =
      ∑ k ∈ Finset.range m, RD J k ω + (CX - ∑ k ∈ Finset.range m, Ck k) := by
    intro ω
    rw [regret_eq_add (diskProd d) hne T f _ hfnn]
    rw [sum_blocks m H T hmH (fun t => f t (response learner f t ω).val +
      f t (response learner f (t+1) ω).val) (fun t ht _ => by rw [hfzero t ht]; simp)]
    have : ∀ k ∈ Finset.range m, ∀ s ∈ Finset.range H,
        f (k * H + s) (response learner f (k * H + s) ω).val +
          f (k * H + s) (response learner f (k * H + s + 1) ω).val =
        g (J k) s (proj k (response learner f (k * H + s) ω).val) +
          g (J k) s (proj k (response learner f (k * H + (s + 1)) ω).val) := by
      intro k hk s hs
      rw [hfblock k (Finset.mem_range.1 hk) s (Finset.mem_range.1 hs)]
      rfl
    rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl (this k hk)]
    simp only [hRD, Finset.sum_add_distrib]
    ring
  have hRDint : ∀ k ∈ Finset.range m, Integrable (RD J k) μ :=
    fun k hk => (hJ k (Finset.mem_range.1 hk)).1
  refine ⟨f, hfadm, ?_, ?_⟩
  · simp_rw [hRX]
    exact (integrable_finsetSum _ hRDint).add (integrable_const _)
  · simp_rw [hRX]
    rw [integral_add (integrable_finsetSum _ hRDint) (integrable_const _),
      integral_finsetSum _ hRDint, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have : (m : ℝ) * (c * Real.log (H : ℝ)) ≤ ∑ k ∈ Finset.range m, ∫ ω, RD J k ω ∂μ := by
      calc (m : ℝ) * (c * Real.log (H : ℝ)) = ∑ k ∈ Finset.range m, c * Real.log (H : ℝ) := by
            simp
        _ ≤ _ := Finset.sum_le_sum fun k hk => (hJ k (Finset.mem_range.1 hk)).2
    linarith

end MinimaxAltRegret.Main.E1prod

open MinimaxAltRegret.Main in
theorem solution (c : ℝ)
    (hdisk : ∀ H : ℕ, 5 ≤ H →
      ∃ (N : ℕ) (env : FiniteEnvironment (Point 2 → ℝ) N), 0 < N ∧
        (∀ j, continuousLosses01 unitDisk H (env.sequence j)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (learner : HistoryLearner unitDisk (Point 2 → ℝ) Ω),
          (∀ j, Integrable (fun ω => alternatingRegret unitDisk H (env.sequence j)
            (fun t => (response learner (env.sequence j) t ω).val)) μ) ∧
          c * Real.log (H : ℝ) ≤
            ∑ j, env.weight j * ∫ ω, alternatingRegret unitDisk H (env.sequence j)
              (fun t => (response learner (env.sequence j) t ω).val) ∂μ) :
    ∀ (d T : ℕ), 2 ≤ d → 5 * (d / 2) ≤ T → ∀ X : Set (Point d),
      X = {x | (∀ k < d/2, (coordinate x (2*k))^2 + (coordinate x (2*k+1))^2 ≤ 1) ∧
        (d % 2 = 1 → |coordinate x (d-1)| ≤ 1)} →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (learner : HistoryLearner X (Point d → ℝ) Ω),
        ∃ f : ℕ → Point d → ℝ, continuousLosses01 X T f ∧
          Integrable (fun ω => alternatingRegret X T f
            (fun t => (response learner f t ω).val)) μ ∧
          ((d / 2 : ℕ) : ℝ) * (c * Real.log ((T / (d / 2) : ℕ) : ℝ)) ≤
            ∫ ω, alternatingRegret X T f (fun t => (response learner f t ω).val) ∂μ :=
  MinimaxAltRegret.Main.E1prod.main c hdisk
