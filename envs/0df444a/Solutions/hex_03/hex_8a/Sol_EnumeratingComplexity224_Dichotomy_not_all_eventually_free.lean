-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.not_all_eventually_free
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:19.695995+00:00
-- url     : https://prove2.me/submissions/8bb0b94c-c709-4a71-8b0b-24e32c546129

import Theorems.hex_60.hex_19.Thm_EnumeratingComplexity224_Dichotomy_stage_step
import Theorems.hex_e1.hex_44.Thm_EnumeratingComplexity224_Dichotomy_process_elementary
import Theorems.hex_d7.hex_37.Thm_EnumeratingComplexity224_Dichotomy_stageOutput_congr

open EnumeratingComplexity224.Dichotomy MeasureTheory

namespace EC224B

theorem step_printed (m : Machine) (p y : Word) (w : Tape) (s : Configuration) :
    s.printed ⊆ (machineStep m p y w s).printed := by
  unfold machineStep
  split
  · exact le_rfl
  · rename_i i _
    generalize (Nat.unpair i).1 = tag
    rcases tag with _ | _ | _ | _ | _ | tag <;> simp [Finset.subset_insert]

theorem stage_mono (m : Machine) (p y : Word) (w : Tape) :
    Monotone (fun t => stageOutput m p y w t) := by
  apply monotone_nat_of_le_succ
  intro t
  exact step_printed m p y w _

theorem extend_prefix (w : Tape) (t i : ℕ) (hi : i < t) :
    EnumeratingComplexity224.Dichotomy.extend (tapePrefix w t) i = w i := by
  simp [EnumeratingComplexity224.Dichotomy.extend, tapePrefix, hi]

theorem fast_eq (p : Machine) (w : Tape) (t : ℕ) :
    fastPosition p t (tapePrefix w t) = stageOutput p [] [] w t := by
  unfold fastPosition
  exact stageOutput_congr p [] [] _ _ t (fun i hi => extend_prefix w t i hi)

/-- Under caseC, positions are eventually constant. -/
theorem caseC_const (m p : Machine) (k l : ℕ) (w : Tape) (T : ℕ)
    (hT : ∀ t ≥ T, frozen (slowState m p k l t w) = false ∧
      released (slowState m p k l t w) = false ∧
      collected (slowState m p k l t w) = false) :
    ∀ t ≥ T, position (slowState m p k l (t + 1) w) = position (slowState m p k l t w) := by
  intro t ht
  have h := (stage_step m p k l w).2 t
  simp only at h
  obtain ⟨_, hrel, hcol⟩ := hT (t + 1) (by omega)
  rcases h with h | h
  · split_ifs at h with hhit
    · rw [h] at hrel; simp [released] at hrel
    · rw [h]; rfl
  · rw [hcol] at h; exact absurd h.1 (by simp)

theorem caseC_bounded (m p : Machine) (k l : ℕ) (w : Tape) (hC : caseC m p k l w) :
    ∃ n, ∀ t, position (slowState m p k l t w) ⊆ Finset.range n := by
  obtain ⟨T, hT⟩ := hC
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (position (slowState m p k l T w))
  refine ⟨n, fun t => ?_⟩
  have hconst : ∀ j, position (slowState m p k l (T + j) w) = position (slowState m p k l T w) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← add_assoc, caseC_const m p k l w T hT (T + j) (by omega), ih]
  have hmono := (process_elementary m p).2.1 k l w
  calc position (slowState m p k l t w) ⊆ position (slowState m p k l (T + t) w) :=
        hmono (by omega)
    _ = _ := hconst t
    _ ⊆ _ := hn

end EC224B

open EC224B

theorem solution (m p : Machine)
    (_hm : OptimalDeterministic m) (_hp : OptimalRandom p)
    (k l : ℕ) (S : Set ℕ) (_hS : S.Infinite)
    (hR : ENNReal.ofReal (dyadic k) ≤ probability p S []) :
    ∃ w : Tape, enumerated p [] [] w = S ∧ ¬caseC m p k l w := by
  classical
  by_contra hcon
  push Not at hcon
  -- hcon : ∀ w, enumerated p [] [] w = S → caseC m p k l w
  set good : Set Tape := {w | enumerated p [] [] w = S} with hgood
  let G : ℕ → Set Tape := fun n =>
    {w | enumerated p [] [] w = S ∧ ∀ t, position (slowState m p k l t w) ⊆ Finset.range n}
  have hGmono : Monotone G := by
    intro a b hab w hw
    exact ⟨hw.1, fun t => (hw.2 t).trans (Finset.range_subset_range.2 hab)⟩
  have hGunion : (⋃ n, G n) = good := by
    ext w
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩; exact hn.1
    · intro hw
      obtain ⟨n, hn⟩ := caseC_bounded m p k l w (hcon w hw)
      exact ⟨n, hw, hn⟩
  have hdk : 0 < dyadic k := by unfold dyadic; positivity
  have hlt : ENNReal.ofReal (dyadic (k + 2)) < ENNReal.ofReal (dyadic k) := by
    rw [ENNReal.ofReal_lt_ofReal_iff hdk]
    unfold dyadic
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hgoodμ : ENNReal.ofReal (dyadic k) ≤ tapeMeasure good := hR
  rw [← hGunion, hGmono.measure_iUnion] at hgoodμ
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp (lt_of_lt_of_le hlt hgoodμ)
  let F : Finset ℕ := (Finset.range n).filter (· ∈ S)
  let E : ℕ → Set Tape := fun t =>
    {w | w ∈ G n ∧ F ⊆ stageOutput p [] [] w t ∧
      ∀ t' ≥ t, frozen (slowState m p k l t' w) = false}
  have hEmono : Monotone E := by
    intro a b hab w hw
    exact ⟨hw.1, hw.2.1.trans (stage_mono p [] [] w hab),
      fun t' ht' => hw.2.2 t' (le_trans hab ht')⟩
  have hEunion : G n ⊆ ⋃ t, E t := by
    intro w hw
    obtain ⟨T, hT⟩ := hcon w hw.1
    have hFS : ∀ x ∈ F, ∃ t, x ∈ stageOutput p [] [] w t := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
      rw [← hw.1] at hxS
      exact hxS
    have : ∃ t1, F ⊆ stageOutput p [] [] w t1 := by
      choose f hf using hFS
      refine ⟨F.attach.sup (fun x => f x.1 x.2), fun x hx => ?_⟩
      exact stage_mono p [] [] w
        (Finset.le_sup (f := fun x : F => f x.1 x.2) (Finset.mem_attach F ⟨x, hx⟩)) (hf x hx)
    obtain ⟨t1, ht1⟩ := this
    refine Set.mem_iUnion.2 ⟨max T t1, hw, ht1.trans (stage_mono p [] [] w (le_max_right _ _)),
      fun t' ht' => (hT t' (le_trans (le_max_left _ _) ht')).1⟩
  have hEμ : tapeMeasure (G n) ≤ ⨆ t, tapeMeasure (E t) := by
    rw [← hEmono.measure_iUnion]; exact measure_mono hEunion
  obtain ⟨t0, ht0⟩ := lt_iSup_iff.mp (lt_of_lt_of_le hn hEμ)
  -- the stage t = t0 + 1
  set t := t0 + 1 with ht
  have hsub : E t0 ⊆ {w | eligible p t F (tapePrefix w t,
      lookup (tapePrefix w t) (history m p k l t)) = true} := by
    intro w hw
    have hwt : w ∈ E t := hEmono (by omega) hw
    obtain ⟨⟨hgw, hrange⟩, hFt, hfr⟩ := hwt
    have hfrz : frozen (slowState m p k l t w) = false := hfr t le_rfl
    have hpos : position (slowState m p k l t w) ⊆ F := by
      intro x hx
      refine Finset.mem_filter.2 ⟨hrange t hx, ?_⟩
      rw [← hgw]
      exact ⟨t, (process_elementary m p).1 k l t w hx⟩
    simp only [Set.mem_ofPred_eq, eligible]
    change (!frozen (slowState m p k l t w) &&
      decide (position (slowState m p k l t w) ⊆ F ∧ F ⊆ fastPosition p t (tapePrefix w t))) = true
    rw [hfrz, fast_eq]
    simp [hpos, hFt]
  have hmeas := (process_elementary m p).2.2.1 k l t (2 ^ (k + 2)) F (by omega)
  simp only at hmeas
  have hhist : history m p k l t =
      collectLoop p k t (2 ^ (k + 2)) (scatterTable m p l t (history m p k l (t - 1))) := by
    rw [ht]; rfl
  rw [← hhist] at hmeas
  have hcoll := (process_elementary m p).2.2.2 k l t F (by omega)
  have hbig : ENNReal.ofReal (dyadic (k + 2)) <
      ENNReal.ofReal ((batchCount p t F (history m p k l t) : ℝ) / (2 : ℝ) ^ t) := by
    rw [← hmeas]
    exact lt_of_lt_of_le ht0 (measure_mono hsub)
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold dyadic; positivity)] at hbig
  unfold dyadic at hbig
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hbig
  have hnat : 2 ^ t < batchCount p t F (history m p k l t) * 2 ^ (k + 2) := by
    exact_mod_cast hbig
  unfold collectable at hcoll
  simp only [decide_eq_false_iff_not, not_le] at hcoll
  rw [mul_comm] at hcoll
  omega
