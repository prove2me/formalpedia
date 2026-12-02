-- Prove2me | solution 1 for SparseSDP.TwoSided.sampleCat_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T14:59:41.267921+00:00
-- url     : https://prove2.me/submissions/05081058-1834-4e53-aba1-4a799d3a176b

import Definitions.hex_6e.hex_21.Def_SparseSDP_TwoSided_Prog
open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
lemma exec_bind {α β : Type} (p : Prog α) (f : α → Prog β) (tape : Tape) (cur cnt : ℕ) :
    (p >>= f).exec tape cur cnt =
      let out := p.exec tape cur cnt
      (f out.1.1).exec tape out.1.2 out.2 := rfl

lemma exec_pure {α : Type} (v : α) (tape : Tape) (cur cnt : ℕ) :
    (pure v : Prog α).exec tape cur cnt = ((v,cur),cnt) := rfl

lemma exec_op {α : Type} (k : ℕ) (v : α) (tape : Tape) (cur cnt : ℕ) :
    (op k v).exec tape cur cnt = ((v,cur),cnt+k) := rfl

lemma exec_tick (k : ℕ) (tape : Tape) (cur cnt : ℕ) :
    (tick k).exec tape cur cnt = (((),cur),cnt+k) := rfl
end SparseSDP.TwoSided
open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
noncomputable def catStep {k : ℕ} (w : Vec k) (rr : ℝ) (i : Fin k)
    (st : ℝ × Fin k) : Prog (ForInStep (ℝ × Fin k)) := do
  tick 1
  let cum ← op 1 (st.1+w i)
  tick 1
  if rr < cum then pure (.done (cum,i)) else pure (.yield (cum,st.2))

noncomputable def catScan {k : ℕ} (w : Vec k) (rr : ℝ) :
    List (Fin k) → ℝ × Fin k → (ℝ × Fin k) × ℕ
  | [],st => (st,0)
  | i::xs,st =>
    if rr < st.1+w i then ((st.1+w i,i),1)
    else let out := catScan w rr xs (st.1+w i,st.2); (out.1,out.2+1)

lemma exec_catStep {k : ℕ} (w : Vec k) (rr : ℝ) (i : Fin k)
    (st : ℝ × Fin k) (tape : Tape) (cur cnt : ℕ) :
    (catStep w rr i st).exec tape cur cnt =
      ((if rr < st.1+w i then .done (st.1+w i,i) else .yield (st.1+w i,st.2),cur),cnt+3) := by
  unfold catStep
  simp only [exec_bind,exec_tick,exec_op]
  by_cases h : rr < st.1+w i <;> simp [h,exec_pure,Nat.add_assoc]

lemma exec_catScan {k : ℕ} (w : Vec k) (rr : ℝ) (xs : List (Fin k))
    (st : ℝ × Fin k) (tape : Tape) (cur cnt : ℕ) :
    (forIn xs st (catStep w rr)).exec tape cur cnt =
      (((catScan w rr xs st).1,cur),cnt+3*(catScan w rr xs st).2) := by
  induction xs generalizing st cnt with
  | nil => simp [List.forIn_nil,exec_pure,catScan]
  | cons i xs ih =>
    rw [List.forIn_cons,exec_bind,exec_catStep]
    by_cases h : rr < st.1+w i
    · simp [h,exec_pure,catScan]
    · simp only [h,ite_false]
      rw [ih]
      simp [catScan,h,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma catScan_steps_le {k : ℕ} (w : Vec k) (rr : ℝ) (xs : List (Fin k)) (st : ℝ × Fin k) :
    (catScan w rr xs st).2 ≤ xs.length := by
  induction xs generalizing st with
  | nil => simp [catScan]
  | cons i xs ih =>
    simp only [catScan,List.length_cons]
    split
    · omega
    · exact Nat.add_le_add_right (ih _) 1

lemma exec_sampleCat {k : ℕ} [NeZero k] (w : Vec k) (tape : Tape) (cur cnt : ℕ) :
    (sampleCat w).exec tape cur cnt =
      ((((catScan w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0)).1.2,cur+1),
        cnt+k+2+3*(catScan w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0)).2)) := by
  unfold sampleCat
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind]
  change (do let rr ← op 1 ((tape cur).2.val * ∑ i,w i); _).exec tape (cur+1) (cnt+k+1) = _
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind]
  have hh := exec_catScan w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0) tape (cur+1) (cnt+k+1+1)
  unfold catStep at hh
  rw [hh]
  rw [exec_pure]

lemma catScan_mem {k : ℕ} (w : Vec k) (rr : ℝ) (xs : List (Fin k))
    (st : ℝ × Fin k) (hlo : st.1 ≤ rr) (hr : rr < st.1+(xs.map w).sum) :
    (catScan w rr xs st).1.2 ∈ xs := by
  induction xs generalizing st with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero] at hr
    exact False.elim ((not_lt_of_ge hlo) hr)
  | cons i xs ih =>
    by_cases h : rr < st.1+w i
    · simp [catScan,h]
    · simp only [catScan,h,ite_false]
      apply List.mem_cons_of_mem
      apply ih _ (le_of_not_gt h)
      simpa only [List.map_cons,List.sum_cons,add_assoc] using hr

noncomputable def beforeWeight {k : ℕ} (w : Vec k) (xs : List (Fin k)) (j : Fin k) : ℝ :=
  ((xs.takeWhile (fun i => i≠j)).map w).sum

lemma beforeWeight_nonneg {k : ℕ} (w : Vec k) (hw : ∀ i, 0 ≤ w i)
    (xs : List (Fin k)) (j : Fin k) : 0 ≤ beforeWeight w xs j := by
  unfold beforeWeight
  exact List.sum_nonneg (by intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact hw i)

lemma catScan_hit_iff {k : ℕ} (w : Vec k) (hw : ∀ i,0 ≤ w i) (rr : ℝ)
    (xs : List (Fin k)) (hn : xs.Nodup) (st : ℝ × Fin k)
    (hlo : st.1 ≤ rr) (hhi : rr < st.1+(xs.map w).sum) (j : Fin k) (hj : j∈xs) :
    (catScan w rr xs st).1.2=j ↔
      st.1+beforeWeight w xs j ≤ rr ∧ rr < st.1+beforeWeight w xs j+w j := by
  induction xs generalizing st with
  | nil => simp at hj
  | cons i xs ih =>
    have hnot := (List.nodup_cons.mp hn).1
    have hnod := (List.nodup_cons.mp hn).2
    by_cases hij : i=j
    · subst j
      have hb : beforeWeight w (i::xs) i=0 := by simp [beforeWeight]
      rw [hb]
      simp only [add_zero]
      by_cases h : rr < st.1+w i
      · simp [catScan,h,hlo]
      · have hm := catScan_mem w rr xs (st.1+w i,st.2) (le_of_not_gt h) (by
          simpa only [List.map_cons,List.sum_cons,add_assoc] using hhi)
        have hne : (catScan w rr xs (st.1+w i,st.2)).1.2≠i := by
          intro he
          exact hnot (he ▸ hm)
        simp [catScan,h,hne]
    · have hmem : j∈xs := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      have hb : beforeWeight w (i::xs) j=w i+beforeWeight w xs j := by
        simp [beforeWeight,hij]
      rw [hb]
      by_cases h : rr < st.1+w i
      · have hge : st.1+w i ≤ st.1+(w i+beforeWeight w xs j) := by
          linarith [beforeWeight_nonneg w hw xs j]
        have hfalse : ¬ st.1+(w i+beforeWeight w xs j) ≤ rr := by linarith
        simp [catScan,h,hij,hfalse]
      · simp only [catScan,h,ite_false]
        have hh := ih hnod (st.1+w i,st.2) (le_of_not_gt h)
          (by simpa only [List.map_cons,List.sum_cons,add_assoc] using hhi) hmem
        simpa only [add_assoc] using hh

lemma beforeWeight_add_le {k : ℕ} (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (xs : List (Fin k)) (j : Fin k) (hj : j∈xs) :
    beforeWeight w xs j+w j ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    by_cases hij : i=j
    · subst j
      simp only [beforeWeight,List.takeWhile_cons,List.map_cons,List.sum_cons]
      simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,List.map_nil,List.sum_nil,zero_add]
      have hs : 0 ≤ (xs.map w).sum := List.sum_nonneg (by
        intro a ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact hw i)
      linarith
    · have hmem : j∈xs := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      have hb : beforeWeight w (i::xs) j=w i+beforeWeight w xs j := by simp [beforeWeight,hij]
      rw [hb,List.map_cons,List.sum_cons]
      linarith [ih hmem]

lemma measurable_catScan {k : ℕ} (w : Vec k) (xs : List (Fin k)) (st : ℝ × Fin k) :
    Measurable (fun rr => (catScan w rr xs st).1.2) := by
  induction xs generalizing st with
  | nil => simpa [catScan] using (measurable_const : Measurable (fun _ : ℝ => st.2))
  | cons i xs ih =>
    have he : (fun rr => (catScan w rr (i::xs) st).1.2) =
        (fun rr => if rr < st.1+w i then i else (catScan w rr xs (st.1+w i,st.2)).1.2) := by
      funext rr
      by_cases h : rr < st.1+w i <;> simp [catScan,h]
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const (ih _)

noncomputable def catChoice {k : ℕ} [NeZero k] (w : Vec k) (v : unitInterval) : Fin k :=
  (catScan w (v.val * ∑ i,w i) (List.finRange k) (0,0)).1.2

lemma measurable_catChoice {k : ℕ} [NeZero k] (w : Vec k) : Measurable (catChoice w) := by
  exact (measurable_catScan w (List.finRange k) (0,0)).comp (by fun_prop)

lemma catChoice_law {k : ℕ} [NeZero k] (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (hW : 0 < ∑ i,w i) (j : Fin k) :
    (volume : Measure unitInterval) {v | catChoice w v=j}=ENNReal.ofReal (w j / ∑ i,w i) := by
  let W := ∑ i,w i
  let a := beforeWeight w (List.finRange k) j
  have ha : 0 ≤ a := beforeWeight_nonneg w hw _ j
  have hab : a+w j ≤ W := by
    simpa only [← List.ofFn_eq_map,List.sum_ofFn] using
      beforeWeight_add_le w hw (List.finRange k) j (List.mem_finRange j)
  have haW : a ≤ W := by linarith [hw j]
  let lo : unitInterval := ⟨a/W,⟨div_nonneg ha hW.le,(div_le_one hW).mpr haW⟩⟩
  let hi : unitInterval := ⟨(a+w j)/W,⟨div_nonneg (by linarith [hw j]) hW.le,(div_le_one hW).mpr hab⟩⟩
  have he : {v : unitInterval | catChoice w v=j} =ᵐ[volume] Set.Ico lo hi := by
    have hnull : ∀ᵐ v : unitInterval ∂volume, v≠1 := Measure.ae_ne volume 1
    filter_upwards [hnull] with v hv
    have hv1 : v.val < 1 := lt_of_le_of_ne v.property.2 (by
      intro he
      apply hv
      apply Subtype.ext
      exact he)
    have hh := catScan_hit_iff w hw (v.val*W) (List.finRange k)
      (List.nodup_finRange k) (0,0) (mul_nonneg v.property.1 hW.le)
      (by simpa only [← List.ofFn_eq_map,List.sum_ofFn,zero_add] using (mul_lt_of_lt_one_left hW hv1))
      j (List.mem_finRange j)
    apply propext
    change (catChoice w v=j) ↔ lo ≤ v ∧ v < hi
    simp only [catChoice,zero_add] at hh
    change _ ↔ a/W ≤ v.val ∧ v.val < (a+w j)/W
    rw [div_le_iff₀ hW,lt_div_iff₀ hW]
    exact hh
  rw [measure_congr he,unitInterval.volume_Ico]
  congr 1
  change (a+w j)/W-a/W=w j/W
  ring

lemma uniformSlot_map (cur : ℕ) :
    tapeLaw.map (fun tape => (tape cur).2)=(volume : Measure unitInterval) := by
  change tapeLaw.map (Prod.snd ∘ (fun tape : Tape => tape cur))=_
  rw [← Measure.map_map measurable_snd (measurable_pi_apply cur)]
  unfold tapeLaw
  rw [Measure.infinitePi_map_eval]
  simp

lemma sampleCat_law {k : ℕ} [NeZero k] (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (hW : 0 < ∑ i,w i) (j : Fin k) (cur cnt : ℕ) :
    tapeLaw {tape | ((sampleCat w).exec tape cur cnt).1.1=j}=
      ENNReal.ofReal (w j / ∑ i,w i) := by
  simp_rw [exec_sampleCat]
  have hm := Measure.map_apply (μ := tapeLaw) (by fun_prop : Measurable (fun tape : Tape => (tape cur).2))
    ((measurable_catChoice w) (measurableSet_singleton j))
  rw [uniformSlot_map] at hm
  exact hm.symm.trans (catChoice_law w hw hW j)

lemma sampleCat_cursor_cost {k : ℕ} [NeZero k] (w : Vec k) (tape : Tape) (cur cnt : ℕ) :
    ((sampleCat w).exec tape cur cnt).1.2=cur+1 ∧
    ((sampleCat w).exec tape cur cnt).2 ≤ cnt+4*k+2 := by
  rw [exec_sampleCat]
  constructor
  · rfl
  · have hh := catScan_steps_le w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0)
    simp only [List.length_finRange] at hh
    dsimp only
    omega

end SparseSDP.TwoSided

theorem solution {k : ℕ} [NeZero k]
    (w : SparseSDP.TwoSided.Vec k) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) (cur cnt : ℕ) :
    (∀ tape : SparseSDP.TwoSided.Tape,
      ((SparseSDP.TwoSided.sampleCat w).exec tape cur cnt).1.2 = cur + 1 ∧
      ((SparseSDP.TwoSided.sampleCat w).exec tape cur cnt).2 ≤ cnt + 4 * k + 2) ∧
    ∀ j, SparseSDP.TwoSided.tapeLaw
      {tape | ((SparseSDP.TwoSided.sampleCat w).exec tape cur cnt).1.1 = j} =
      ENNReal.ofReal (w j / ∑ i, w i)  := by
  constructor
  · intro tape
    exact SparseSDP.TwoSided.sampleCat_cursor_cost w tape cur cnt
  · intro j
    exact SparseSDP.TwoSided.sampleCat_law w hw hW j cur cnt
