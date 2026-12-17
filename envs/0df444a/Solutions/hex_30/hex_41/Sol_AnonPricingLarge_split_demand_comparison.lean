-- Prove2me | solution 1 for AnonPricingLarge.split_demand_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:27:51.330753+00:00
-- url     : https://prove2.me/submissions/49bf9de0-2fe6-42d1-ae24-bdb025a0adae

import Mathlib

private def demandStep (p : ℝ) (f : ℕ → ℝ) (m : ℕ) := (1-p)*f m + p*f (m+1)
private def demandFold (ps : List ℝ) (f : ℕ → ℝ) : ℕ → ℝ :=
  ps.foldr demandStep f
private def demandSlope (f : ℕ → ℝ) (m : ℕ) := f (m+1)-f m
private def Shape (f : ℕ → ℝ) := (∀ m, 0 ≤ demandSlope f m) ∧ ∀ m, demandSlope f (m+1) ≤ demandSlope f m

private lemma step_eq (p : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    demandStep p f m = f m + p * demandSlope f m := by unfold demandStep demandSlope; ring

private lemma slope_step (p : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    demandSlope (demandStep p f) m = (1-p)*demandSlope f m + p*demandSlope f (m+1) := by
  unfold demandSlope demandStep; ring

private lemma shaped_step {p : ℝ} (hp : p ∈ Set.Icc 0 1) {f : ℕ → ℝ} (hf : Shape f) : Shape (demandStep p f) := by
  constructor
  · intro m
    rw [slope_step]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (hf.1 m)) (mul_nonneg hp.1 (hf.1 _))
  · intro m
    rw [slope_step, slope_step]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2 _) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (hf.2 _) hp.1)

private lemma shaped_fold {ps : List ℝ} (hp : ∀ p ∈ ps, p ∈ Set.Icc 0 1) {f : ℕ → ℝ} (hf : Shape f) :
    Shape (demandFold ps f) ∧ ∀ m, demandSlope (demandFold ps f) m ≤ demandSlope f m := by
  induction ps with
  | nil => exact ⟨hf, fun _ => le_rfl⟩
  | cons p ps ih =>
    obtain ⟨hf', hsl⟩ := ih (fun q hq => hp _ (List.mem_cons_of_mem _ hq))
    have hp' := hp p List.mem_cons_self
    refine ⟨shaped_step hp' hf', fun m => ?_⟩
    change demandSlope (demandStep p (demandFold ps f)) m ≤ _
    rw [slope_step]
    have := mul_le_mul_of_nonneg_left (hf'.2 m) hp'.1
    linarith [hsl m]

private lemma step_mono {p : ℝ} (hp : p ∈ Set.Icc 0 1) {f g : ℕ → ℝ} (h : ∀ m, f m ≤ g m) (m : ℕ) :
    demandStep p f m ≤ demandStep p g m :=
  add_le_add (mul_le_mul_of_nonneg_left (h m) (sub_nonneg.mpr hp.2)) (mul_le_mul_of_nonneg_left (h _) hp.1)

private lemma thin_fold {ps : List ℝ} (hp : ∀ p ∈ ps, p ∈ Set.Icc 0 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) {f : ℕ → ℝ} (hf : Shape f) (m : ℕ) :
    (1-t)*f m + t*demandFold ps f m ≤ demandFold (ps.map (t*·)) f m := by
  induction ps generalizing m with
  | nil => simp [demandFold]; linarith
  | cons p ps ih =>
    have hp' := hp p List.mem_cons_self
    have ht' : t*p ∈ Set.Icc 0 1 := ⟨mul_nonneg ht.1 hp'.1, mul_le_one₀ ht.2 hp'.1 hp'.2⟩
    have hrest := fun q (hq : q ∈ ps) => hp q (List.mem_cons_of_mem _ hq)
    have hsl := (shaped_fold hrest hf).2 m
    have hpos := mul_nonneg (mul_nonneg ht.1 hp'.1) (sub_nonneg.mpr ht.2)
    change _ ≤ demandStep (t*p) (demandFold (ps.map (t*·)) f) m
    apply le_trans _ (step_mono ht' (fun j => ih hrest j) m)
    change (1-t)*f m + t*demandStep p (demandFold ps f) m ≤ _
    unfold demandStep
    dsimp
    unfold demandSlope at hsl
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr hsl)]

private lemma group_fold {ps : List ℝ} (hp : ∀ p ∈ ps, p ∈ Set.Icc 0 1) {f : ℕ → ℝ} (hf : Shape f) (m : ℕ) :
    demandFold ps f m ≤ f m + ps.sum * demandSlope f m := by
  induction ps with
  | nil => simp [demandFold]
  | cons p ps ih =>
    have hrest := fun q (hq : q ∈ ps) => hp q (List.mem_cons_of_mem _ hq)
    have hs := (shaped_fold hrest hf).2 m
    have hp' := hp p List.mem_cons_self
    change demandStep p (demandFold ps f) m ≤ _
    rw [step_eq, List.sum_cons]
    linarith [ih hrest, mul_le_mul_of_nonneg_left hs hp'.1]

private lemma compare_groups (gs : List (ℝ × List ℝ))
    (hp : ∀ g ∈ gs, g.1 ∈ Set.Icc 0 1)
    (hq : ∀ g ∈ gs, ∀ q ∈ g.2, q ∈ Set.Icc 0 1)
    (hmean : ∀ g ∈ gs, g.2.sum ≤ g.1) {f : ℕ → ℝ} (hf : Shape f) (m : ℕ) :
    demandFold (gs.flatMap Prod.snd) f m ≤ demandFold (gs.map Prod.fst) f m := by
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    have H := fun z => ih (fun g hg => hp g (List.mem_cons_of_mem _ hg))
      (fun g hg => hq g (List.mem_cons_of_mem _ hg)) (fun g hg => hmean g (List.mem_cons_of_mem _ hg)) z
    let u := demandFold (gs.flatMap Prod.snd) f
    have hshape : Shape u := (shaped_fold (ps := gs.flatMap Prod.snd) (by
      intro p hp'
      obtain ⟨g,hg,hp'⟩ := List.mem_flatMap.mp hp'
      exact hq g (List.mem_cons_of_mem _ hg) p hp') hf).1
    have hbound := group_fold (hq g List.mem_cons_self) hshape m
    change demandFold (g.2 ++ gs.flatMap Prod.snd) f m ≤ _
    rw [show demandFold (g.2 ++ gs.flatMap Prod.snd) f = demandFold g.2 u by simp [demandFold,u]]
    apply le_trans _ (step_mono (hp g List.mem_cons_self) H m)
    change _ ≤ demandStep g.1 u m
    rw [step_eq]
    exact hbound.trans (by gcongr; exacts [hshape.1 m,hmean g List.mem_cons_self])

private lemma cap_shape (k : ℕ) : Shape (fun m => (min k m : ℕ)) := by
  constructor <;> intro m <;> unfold demandSlope <;> dsimp only 
  all_goals simp only [min_def] <;> split_ifs <;> push_cast <;> rify at * <;> linarith

theorem solution (k : ℕ) (gs : List (ℝ × List ℝ)) (t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hp : ∀ g ∈ gs, g.1 ∈ Set.Icc 0 1)
    (hq : ∀ g ∈ gs, ∀ q ∈ g.2, q ∈ Set.Icc 0 1)
    (hmean : ∀ g ∈ gs, t*g.2.sum ≤ g.1) :
    t * (gs.flatMap Prod.snd).foldr (fun p f m => (1-p)*f m + p*f (m+1)) (fun m => ((min k m : ℕ) : ℝ)) 0 ≤
    (gs.map Prod.fst).foldr (fun p f m => (1-p)*f m + p*f (m+1)) (fun m => ((min k m : ℕ) : ℝ)) 0 := by
  let thin (g : ℝ × List ℝ) := (g.1,g.2.map (t*·))
  have hs := thin_fold (ps:=gs.flatMap Prod.snd) (fun p hp' => by
    obtain ⟨g,hg,hpg⟩ := List.mem_flatMap.mp hp'
    exact hq _ hg _ hpg) ht (cap_shape k) 0
  simp only [Nat.min_zero,Nat.cast_zero,mul_zero,zero_add] at hs
  apply hs.trans
  have hcomp := compare_groups (gs.map thin) (by
    intro g hg; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg; exact hp a ha) (by
    simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    intro g hg q hq'
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq'
    exact ⟨mul_nonneg ht.1 (hq _ hg _ ha).1, mul_le_one₀ ht.2 (hq _ hg _ ha).1 (hq _ hg _ ha).2⟩)
    (by
      intro g hg; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      change (a.2.map (t*·)).sum ≤ a.1
      have he := List.sum_map_mul_left (l:=a.2) (r:=t) (f:=id)
      simpa using he.trans_le (by simpa using hmean a ha)) (cap_shape k) 0
  change demandFold _ _ _ ≤ demandFold (gs.map Prod.fst) _ _
  simpa [thin, List.flatMap_map, List.map_flatMap, Function.comp_def, demandFold,demandStep] using hcomp
