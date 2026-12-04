-- Prove2me | solution 1 for NodeStableProj.Main.proposition_3_7
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:55:30.757561+00:00
-- url     : https://prove2.me/submissions/f8f0b15e-c887-47d5-a4f8-0b03ae6eeaae

import Mathlib
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent

section
/-! Disproof of Proposition 3.7 as stated (mechanisms need not be measurable in their tape). -/

open MeasureTheory Set
open NodeStableProj.Main

namespace NodeStableProj.Dev.P37gen

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

/-! ### A non-measurable subset of the unit interval -/

lemma exists_not_measurable : ∃ V : Set unitInterval, ¬ MeasurableSet V := by
  by_contra h
  push Not at h
  have hgen : (inferInstance : MeasurableSpace unitInterval)
      = MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet unitInterval) :=
    (MeasurableSpace.generateFrom_countableGeneratingSet).symm
  have h1 : Cardinal.mk {s : Set unitInterval |
      @MeasurableSet unitInterval
        (MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet unitInterval)) s}
      ≤ Cardinal.continuum :=
    MeasurableSpace.cardinal_measurableSet_le_continuum
      (le_trans (Cardinal.le_aleph0_iff_set_countable.2
        MeasurableSpace.countable_countableGeneratingSet) Cardinal.aleph0_le_continuum)
  rw [← hgen] at h1
  have h2 : {s : Set unitInterval | MeasurableSet s} = univ := eq_univ_of_forall h
  rw [h2, Cardinal.mk_univ, Cardinal.mk_set] at h1
  have h3 : Cardinal.mk unitInterval = Cardinal.continuum :=
    Cardinal.mk_Icc_real zero_lt_one
  rw [h3] at h1
  exact absurd h1 (not_le.2 (Cardinal.cantor _))

noncomputable def V : Set unitInterval := Classical.choose exists_not_measurable
lemma V_nm : ¬ MeasurableSet V := Classical.choose_spec exists_not_measurable

/-! ### Mechanisms answering according to their first input -/

abbrev X := Fin 3 × Bool

noncomputable def mech (r : X → (ℕ → unitInterval) → Fin 4) : Mechanism X (Fin 4) where
  resp ω xs := r (xs.headD (0, false)) ω

def sel (b : Bool) (q : X × X × Unit) : X := if b then q.2.1 else q.1

lemma single_exec (r : X → (ℕ → unitInterval) → Fin 4) {Z : Type}
    (A : Adversary Unit X (Fin 4) Z) (b : Bool) (ωA : ℕ → unitInterval)
    (ωM : Unit → ℕ → unitInterval) (t : ℕ) :
    (execution (fun _ => mech r) A b ωA ωM t).map (fun s => s.2.2.2)
        = List.replicate t (r (sel b (A.query ωA [])) (ωM ())) ∧
      ∀ s ∈ (execution (fun _ => mech r) A b ωA ωM t).head?,
        (if b then s.2.1 else s.1) = sel b (A.query ωA []) := by
  induction t with
  | zero => simp [execution]
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨H, hH⟩ : ∃ H, H = execution (fun _ => mech r) A b ωA ωM t := ⟨_, rfl⟩
    rw [← hH] at ih1 ih2
    obtain ⟨q, hq⟩ : ∃ q, q = A.query ωA (H.map fun s => s.2.2.2) := ⟨_, rfl⟩
    have hhead : ((H.map fun s => if b then s.2.1 else s.1)
        ++ [if b then q.2.1 else q.1]).headD (0, false) = sel b (A.query ωA []) := by
      cases H with
      | nil =>
        simp only [List.map_nil] at hq
        simp [sel, hq]
      | cons s H =>
        simpa using ih2 s (by simp)
    have hf : (H.filter fun _ => decide True) = H := List.filter_eq_self.2 (by simp)
    have hE : execution (fun _ => mech r) A b ωA ωM (t + 1)
        = H ++ [(q.1, q.2.1, q.2.2, r (sel b (A.query ωA [])) (ωM ()))] := by
      simp only [execution]
      rw [← hH, ← hq, hf]
      simp only [mech]
      rw [hhead]
    constructor
    · rw [hE, List.map_append, ih1, List.replicate_succ']
      rfl
    · intro s hs
      rw [hE] at hs
      cases H with
      | nil =>
        simp at hs
        subst hs
        simp only [List.map_nil] at hq
        simp [sel, hq]
      | cons s' H =>
        simp at hs
        subst hs
        exact ih2 s' (by simp)

lemma single_outcome (r : X → (ℕ → unitInterval) → Fin 4) {Z : Type}
    (A : Adversary Unit X (Fin 4) Z) (b : Bool)
    (ω : (ℕ → unitInterval) × (Unit → ℕ → unitInterval)) :
    compositionOutcome (fun _ => mech r) A b ω
      = A.out ω.1 (List.replicate A.T (r (sel b (A.query ω.1 [])) (ω.2 ()))) := by
  unfold compositionOutcome
  rw [(single_exec r A b ω.1 ω.2 A.T).1]

/-- Measurability of the `ω`-sections. -/
lemma single_section (r : X → (ℕ → unitInterval) → Fin 4) {Z : Type} [MeasurableSpace Z]
    (A : Adversary Unit X (Fin 4) Z) (b : Bool)
    (hm : Measurable (compositionOutcome (fun _ => mech r) A b))
    (O : Set Z) (hO : MeasurableSet O) (ωA : ℕ → unitInterval) :
    MeasurableSet {ω : ℕ → unitInterval |
      A.out ωA (List.replicate A.T (r (sel b (A.query ωA [])) ω)) ∈ O} := by
  have h : Measurable fun ω : ℕ → unitInterval => compositionOutcome (fun _ => mech r) A b
      (ωA, fun _ : Unit => ω) :=
    hm.comp (measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id))
  have := h hO
  simpa only [preimage, single_outcome] using this

lemma single_law (r : X → (ℕ → unitInterval) → Fin 4) {Z : Type} [MeasurableSpace Z]
    (A : Adversary Unit X (Fin 4) Z) (b : Bool)
    (hm : Measurable (compositionOutcome (fun _ => mech r) A b))
    (O : Set Z) (hO : MeasurableSet O) :
    compositionLaw (fun _ => mech r) A b O
      = ∫⁻ ωA, tapeLaw {ω | A.out ωA (List.replicate A.T (r (sel b (A.query ωA [])) ω)) ∈ O}
          ∂tapeLaw := by
  unfold compositionLaw
  rw [Measure.map_apply hm hO, Measure.prod_apply (hm hO)]
  refine lintegral_congr fun ωA => ?_
  have e : Prod.mk ωA ⁻¹' (compositionOutcome (fun _ => mech r) A b ⁻¹' O)
      = (fun x : Unit → ℕ → unitInterval => x ()) ⁻¹'
        {ω | A.out ωA (List.replicate A.T (r (sel b (A.query ωA [])) ω)) ∈ O} := by
    ext x
    simp only [mem_preimage, mem_setOf_eq, single_outcome]
  rw [e]
  exact (measurePreserving_eval_infinitePi (fun _ : Unit => tapeLaw) ()).measure_preimage
    (single_section r A b hm O hO ωA).nullMeasurableSet

/-! ### The nice mechanism: a finite `log 2`-DP mechanism -/

def peak (b : Bool) (y : Fin 3) : ℕ := if b then ![1, 4, 4] y else ![2, 2, 8] y

def base (i : Fin 3) : ℕ := ![1, 2, 4] i

def tblList (x : X) : List (Fin 4) :=
  let others := ([0, 1, 2] : List (Fin 3)).filter (fun i => decide (i ≠ x.1))
  let l := List.replicate (peak x.2 x.1) x.1.castSucc
    ++ others.flatMap (fun i => List.replicate (base i) i.castSucc)
  l ++ List.replicate (32 - l.length) 3

def tbl (x : X) (k : Fin 32) : Fin 4 := (tblList x).getD k.val 3

lemma tbl_count : ∀ x x' : X, ∀ i : Fin 4,
    (Finset.univ.filter fun k => tbl x k = i).card
      ≤ 2 * (Finset.univ.filter fun k => tbl x' k = i).card := by decide

lemma tbl_peak : ∀ (b : Bool) (y : Fin 3) (k : Fin 32),
    tbl (y, b) k = y.castSucc ↔ k.val < peak b y := by decide

noncomputable def slot (ω : ℕ → unitInterval) : Fin 32 :=
  ⟨min ⌊(ω 0 : ℝ) * 32⌋₊ 31, by omega⟩

lemma slot_meas : Measurable slot := by
  have h : Measurable fun ω : ℕ → unitInterval => min ⌊(ω 0 : ℝ) * 32⌋₊ 31 := by
    have h0 : Measurable fun ω : ℕ → unitInterval => (ω 0 : ℝ) * 32 :=
      (measurable_subtype_coe.comp (measurable_pi_apply 0)).mul_const 32
    exact (Nat.measurable_floor.comp h0).min measurable_const
  refine measurable_to_countable' fun k => ?_
  have e : slot ⁻¹' {k} = (fun ω : ℕ → unitInterval => min ⌊(ω 0 : ℝ) * 32⌋₊ 31) ⁻¹' {k.val} := by
    ext ω
    simp [slot, Fin.ext_iff]
  rw [e]
  exact h (measurableSet_singleton _)

lemma eval0 : MeasurePreserving (fun ω : ℕ → unitInterval => ω 0) tapeLaw volume :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) 0

lemma slot_singleton (k : Fin 32) : tapeLaw (slot ⁻¹' {k}) = ENNReal.ofReal (1 / 32) := by
  obtain ⟨S, hS⟩ : ∃ S : Set unitInterval,
      S = {t : unitInterval | min ⌊(t : ℝ) * 32⌋₊ 31 = k.val} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    have h : Measurable fun t : unitInterval => min ⌊(t : ℝ) * 32⌋₊ 31 :=
      (Nat.measurable_floor.comp (measurable_subtype_coe.mul_const 32)).min measurable_const
    rw [hS]
    exact h (measurableSet_singleton k.val)
  have e : slot ⁻¹' {k} = (fun ω : ℕ → unitInterval => ω 0) ⁻¹' S := by
    ext ω
    simp [slot, hS, Fin.ext_iff]
  rw [e, eval0.measure_preimage hSm.nullMeasurableSet, unitInterval.volume_apply]
  have hk := k.2
  by_cases h31 : k.val < 31
  · have : Subtype.val '' S = Ico ((k.val : ℝ) / 32) (((k.val : ℝ) + 1) / 32) := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [hS] at hu
        have hu' : ⌊(u : ℝ) * 32⌋₊ = k.val := by
          simp only [mem_setOf_eq] at hu
          omega
        rw [Nat.floor_eq_iff (mul_nonneg u.2.1 (by norm_num))] at hu'
        constructor
        · rw [div_le_iff₀ (by norm_num)]; exact hu'.1
        · rw [lt_div_iff₀ (by norm_num)]; exact hu'.2
      · rintro ⟨h1, h2⟩
        rw [div_le_iff₀ (by norm_num)] at h1
        rw [lt_div_iff₀ (by norm_num)] at h2
        have h0 : 0 ≤ t := by
          have : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
          linarith
        have h1' : t ≤ 1 := by
          have : (k.val : ℝ) + 1 ≤ 32 := by exact_mod_cast hk
          linarith
        refine ⟨⟨t, h0, h1'⟩, ?_, rfl⟩
        rw [hS]
        have : ⌊t * 32⌋₊ = k.val := by
          rw [Nat.floor_eq_iff (mul_nonneg h0 (by norm_num))]
          exact ⟨h1, h2⟩
        simp only [mem_setOf_eq, this]
        omega
    rw [this, Real.volume_Ico]
    congr 1
    ring
  · have hk31 : k.val = 31 := by omega
    have : Subtype.val '' S = Icc ((31 : ℝ) / 32) 1 := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [hS] at hu
        have hu' : 31 ≤ ⌊(u : ℝ) * 32⌋₊ := by
          simp only [mem_setOf_eq] at hu
          omega
        rw [Nat.le_floor_iff (mul_nonneg u.2.1 (by norm_num))] at hu'
        push_cast at hu'
        refine ⟨?_, u.2.2⟩
        rw [div_le_iff₀ (by norm_num)]; exact hu'
      · rintro ⟨h1, h2⟩
        rw [div_le_iff₀ (by norm_num)] at h1
        have h0 : 0 ≤ t := by linarith
        refine ⟨⟨t, h0, h2⟩, ?_, rfl⟩
        rw [hS]
        have : 31 ≤ ⌊t * 32⌋₊ := by
          rw [Nat.le_floor_iff (mul_nonneg h0 (by norm_num))]
          push_cast; exact h1
        simp only [mem_setOf_eq]
        omega
    rw [this, Real.volume_Icc]
    congr 1
    ring

lemma slot_measure (T : Finset (Fin 32)) :
    tapeLaw (slot ⁻¹' ↑T) = T.card * ENNReal.ofReal (1 / 32) := by
  rw [← sum_measure_preimage_singleton T (fun k _ => slot_meas (measurableSet_singleton k))]
  simp only [slot_singleton, Finset.sum_const, nsmul_eq_mul]

noncomputable def r1 (x : X) (ω : ℕ → unitInterval) : Fin 4 := tbl x (slot ω)

lemma r1_bound (x x' : X) (S : Set (Fin 4)) :
    tapeLaw (r1 x ⁻¹' S) ≤ 2 * tapeLaw (r1 x' ⁻¹' S) := by
  classical
  have key : ∀ x : X, tapeLaw (r1 x ⁻¹' S)
      = ((Finset.univ.filter fun k => tbl x k ∈ S).card : ENNReal) * ENNReal.ofReal (1 / 32) := by
    intro x
    rw [← slot_measure]
    congr 1
    ext ω
    simp [r1]
  rw [key, key, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have card : ∀ x : X, (Finset.univ.filter fun k => tbl x k ∈ S).card
      = ∑ i ∈ Finset.univ.filter (fun i => i ∈ S),
          (Finset.univ.filter fun k => tbl x k = i).card := by
    intro x
    rw [Finset.card_eq_sum_card_fiberwise (f := tbl x)
      (t := Finset.univ.filter (fun i => i ∈ S))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro k _
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [h]
        exact (Finset.mem_filter.1 hi).2
    · intro k hk
      simpa using hk
  have : (Finset.univ.filter fun k => tbl x k ∈ S).card
      ≤ 2 * (Finset.univ.filter fun k => tbl x' k ∈ S).card := by
    rw [card, card, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => tbl_count x x' i
  exact_mod_cast this

lemma exp_log2 : ENNReal.ofReal (Real.exp (Real.log 2)) = 2 := by
  rw [Real.exp_log (by norm_num)]
  simp

lemma dp1 : IsContinualDP (mech r1) (Real.log 2) := by
  intro Z _ A hA O hO
  have half : ∀ b b' : Bool, compositionLaw (fun _ => mech r1) A b O
      ≤ 2 * compositionLaw (fun _ => mech r1) A b' O := by
    intro b b'
    rw [single_law r1 A b (hA.1 b) O hO, single_law r1 A b' (hA.1 b') O hO,
      ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun ωA => ?_
    exact r1_bound (sel b (A.query ωA [])) (sel b' (A.query ωA []))
      {y | A.out ωA (List.replicate A.T y) ∈ O}
  rw [exp_log2, ENNReal.ofReal_zero, add_zero, add_zero]
  exact ⟨half false true, half true false⟩

/-! ### The wild mechanism: private because no adversary can look at it measurably -/

noncomputable def r2 (x : X) (ω : ℕ → unitInterval) : Fin 4 :=
  open Classical in
  if x.2 then (if ω 0 = 0 then (if ω 1 ∈ V then 1 else 2) else 0)
  else (if ω 0 = 0 then (if ω 1 ∈ V then 0 else 1) else 2)

def probe (t : unitInterval) : ℕ → unitInterval := fun n => if n = 0 then 0 else t

lemma probe_meas : Measurable probe := by
  refine measurable_pi_lambda _ fun n => ?_
  unfold probe
  split_ifs
  · exact measurable_const
  · exact measurable_id

lemma split_eq (g : Fin 4 → Prop) (i j : Fin 4)
    (h : MeasurableSet {t : unitInterval | open Classical in g (if t ∈ V then i else j)}) :
    g i ↔ g j := by
  classical
  by_contra hne
  apply V_nm
  by_cases hi : g i
  · have hj : ¬ g j := fun hj => hne (iff_of_true hi hj)
    have e : {t : unitInterval | g (if t ∈ V then i else j)} = V := by
      ext t
      by_cases ht : t ∈ V <;> simp [ht, hi, hj]
    rwa [e] at h
  · have hj : g j := by
      by_contra hj
      exact hne (iff_of_false hi hj)
    have e : {t : unitInterval | g (if t ∈ V then i else j)} = Vᶜ := by
      ext t
      by_cases ht : t ∈ V <;> simp [ht, hi, hj]
    rw [e] at h
    exact h.of_compl

lemma dp2 : IsContinualDP (mech r2) (Real.log 2) := by
  intro Z _ A hA O hO
  have eq : compositionLaw (fun _ => mech r2) A false O
      = compositionLaw (fun _ => mech r2) A true O := by
    rw [single_law r2 A false (hA.1 false) O hO, single_law r2 A true (hA.1 true) O hO]
    refine lintegral_congr fun ωA => ?_
    obtain ⟨g, hg⟩ : ∃ g : Fin 4 → Prop,
        g = fun y => A.out ωA (List.replicate A.T y) ∈ O := ⟨_, rfl⟩
    have sec : ∀ b : Bool, MeasurableSet {ω | g (r2 (sel b (A.query ωA [])) ω)} := by
      intro b
      rw [hg]
      exact single_section r2 A b (hA.1 b) O hO ωA
    have goal : {ω | g (r2 (sel false (A.query ωA [])) ω)}
        = {ω | g (r2 (sel true (A.query ωA [])) ω)} := by
      have m0 := sec false
      have m1 := sec true
      obtain ⟨x0, hx0⟩ : ∃ x, x = sel false (A.query ωA []) := ⟨_, rfl⟩
      obtain ⟨x1, hx1⟩ : ∃ x, x = sel true (A.query ωA []) := ⟨_, rfl⟩
      rw [← hx0] at m0 ⊢
      rw [← hx1] at m1 ⊢
      by_cases hsame : x0.2 = x1.2
      · have : r2 x0 = r2 x1 := by
          funext ω
          unfold r2
          rw [hsame]
        rw [this]
      have atoms : ∀ x : X, MeasurableSet {ω | g (r2 x ω)} →
          (x.2 = false → (g 0 ↔ g 1)) ∧ (x.2 = true → (g 1 ↔ g 2)) := by
        intro x hx
        have h := probe_meas hx
        constructor
        · intro hb
          apply split_eq g 0 1
          have e : probe ⁻¹' {ω | g (r2 x ω)}
              = {t : unitInterval | open Classical in g (if t ∈ V then 0 else 1)} := by
            ext t
            by_cases ht : t ∈ V <;> simp [r2, probe, hb, ht]
          rwa [e] at h
        · intro hb
          apply split_eq g 1 2
          have e : probe ⁻¹' {ω | g (r2 x ω)}
              = {t : unitInterval | open Classical in g (if t ∈ V then 1 else 2)} := by
            ext t
            by_cases ht : t ∈ V <;> simp [r2, probe, hb, ht]
          rwa [e] at h
      have h012 : (g 0 ↔ g 1) ∧ (g 1 ↔ g 2) := by
        cases hb : x0.2
        · have hb1 : x1.2 = true := by
            revert hsame; rw [hb]; cases x1.2 <;> simp
          exact ⟨(atoms x0 m0).1 hb, (atoms x1 m1).2 hb1⟩
        · have hb1 : x1.2 = false := by
            revert hsame; rw [hb]; cases x1.2 <;> simp
          exact ⟨(atoms x1 m1).1 hb1, (atoms x0 m0).2 hb⟩
      have const : ∀ (x : X) (ω), g (r2 x ω) ↔ g 0 := by
        intro x ω
        have a : g 1 ↔ g 0 := h012.1.symm
        have c : g 2 ↔ g 0 := h012.2.symm.trans a
        unfold r2
        split_ifs <;> first | exact Iff.rfl | exact a | exact c
      ext ω
      exact (const x0 ω).trans (const x1 ω).symm
    have := congrArg tapeLaw goal
    rw [hg] at this
    exact this
  rw [exp_log2, ENNReal.ofReal_zero, add_zero, add_zero, eq]
  exact ⟨le_mul_of_one_le_left zero_le one_le_two, le_mul_of_one_le_left zero_le one_le_two⟩

/-! ### The composition -/

noncomputable def M (j : Bool) : Mechanism X (Fin 4) := if j then mech r2 else mech r1

def A : Adversary Bool X (Fin 4) Bool where
  T := 2
  query _ ys :=
    match ys with
    | [] => ((0, false), (0, true), true)
    | z :: _ =>
      let y : Fin 3 := if h : z.val < 3 then ⟨z.val, h⟩ else 0
      ((y, false), (y, true), false)
  out _ ys :=
    match ys with
    | [z, a] => decide (a = z)
    | _ => false

def idx3 (z : Fin 4) : Fin 3 := if h : z.val < 3 then ⟨z.val, h⟩ else 0

lemma exec2 (b : Bool) (ωA : ℕ → unitInterval) (ωM : Bool → ℕ → unitInterval) :
    execution M A b ωA ωM 2 =
      [((0, false), (0, true), true, r2 (0, b) (ωM true)),
       ((idx3 (r2 (0, b) (ωM true)), false), (idx3 (r2 (0, b) (ωM true)), true), false,
          r1 (idx3 (r2 (0, b) (ωM true)), b) (ωM false))] := by
  cases b <;> simp [execution, A, M, mech, idx3]

noncomputable def lvl (b : Bool) (ω : ℕ → unitInterval) : ℕ :=
  if b then (if ω 0 = 0 then 4 else 1) else (if ω 0 = 0 then 2 else 8)

lemma r2_idx (b : Bool) (ω : ℕ → unitInterval) :
    (idx3 (r2 (0, b) ω)).castSucc = r2 (0, b) ω ∧ peak b (idx3 (r2 (0, b) ω)) = lvl b ω := by
  cases b <;> by_cases h0 : ω 0 = 0 <;> by_cases h1 : ω 1 ∈ V <;>
    simp [r2, lvl, idx3, peak, h0, h1]

lemma outcome (b : Bool) (ω : (ℕ → unitInterval) × (Bool → ℕ → unitInterval)) :
    compositionOutcome M A b ω = decide ((slot (ω.2 false)).val < lvl b (ω.2 true)) := by
  unfold compositionOutcome
  show A.out ω.1 ((execution M A b ω.1 ω.2 2).map fun r => r.2.2.2) = _
  rw [exec2]
  show decide (r1 (idx3 (r2 (0, b) (ω.2 true)), b) (ω.2 false) = r2 (0, b) (ω.2 true)) = _
  obtain ⟨h1, h2⟩ := r2_idx b (ω.2 true)
  apply decide_eq_decide.2
  rw [← h2, ← tbl_peak]
  unfold r1
  rw [h1]

lemma outcome_meas (b : Bool) : Measurable (compositionOutcome M A b) := by
  have e : compositionOutcome M A b = fun ω =>
      decide ((slot (ω.2 false)).val < lvl b (ω.2 true)) := funext (outcome b)
  rw [e]
  have h1 : Measurable fun ω : (ℕ → unitInterval) × (Bool → ℕ → unitInterval) =>
      (slot (ω.2 false)).val :=
    (measurable_of_countable (fun k : Fin 32 => k.val)).comp
      (slot_meas.comp ((measurable_pi_apply false).comp measurable_snd))
  have h2 : Measurable fun ω : (ℕ → unitInterval) × (Bool → ℕ → unitInterval) =>
      lvl b (ω.2 true) := by
    have h0 : MeasurableSet {ω : (ℕ → unitInterval) × (Bool → ℕ → unitInterval) |
        ω.2 true 0 = 0} :=
      ((measurable_pi_apply 0).comp ((measurable_pi_apply true).comp measurable_snd))
        (measurableSet_singleton 0)
    cases b
    · simp only [lvl, Bool.false_eq_true, if_false]
      exact Measurable.ite h0 measurable_const measurable_const
    · simp only [lvl, if_true]
      exact Measurable.ite h0 measurable_const measurable_const
  refine measurable_to_countable' fun z => ?_
  have hs : MeasurableSet {ω : (ℕ → unitInterval) × (Bool → ℕ → unitInterval) |
      (slot (ω.2 false)).val < lvl b (ω.2 true)} := measurableSet_lt h1 h2
  cases z
  · convert hs.compl using 1
    ext ω; simp
  · convert hs using 1
    ext ω; simp

lemma sparse : IsSparseComposition M A 2 := by
  refine ⟨outcome_meas, fun b ωA ωM => ?_⟩
  have hT : A.T = 2 := rfl
  simp only [hT, exec2]
  constructor
  · exact le_trans (List.length_filter_le _ _) (by simp)
  · intro j
    cases j <;> simp

lemma law (b : Bool) :
    compositionLaw M A b {true} = (if b then 1 else 8) * ENNReal.ofReal (1 / 32) := by
  have mp : MeasurePreserving
      (fun ω : (ℕ → unitInterval) × (Bool → ℕ → unitInterval) => ω.2)
      (tapeLaw.prod (Measure.infinitePi fun _ : Bool => tapeLaw))
      (Measure.infinitePi fun _ : Bool => tapeLaw) := measurePreserving_snd
  have mpj : ∀ j : Bool, MeasurePreserving
      (fun ω : (ℕ → unitInterval) × (Bool → ℕ → unitInterval) => ω.2 j)
      (tapeLaw.prod (Measure.infinitePi fun _ : Bool => tapeLaw)) tapeLaw := fun j =>
    (measurePreserving_eval_infinitePi (fun _ : Bool => tapeLaw) j).comp mp
  have hae : ∀ᵐ ω ∂(tapeLaw.prod (Measure.infinitePi fun _ : Bool => tapeLaw)),
      ω.2 true 0 ≠ 0 := by
    have h := (eval0.comp (mpj true)).measure_preimage
      (measurableSet_singleton (0 : unitInterval)).nullMeasurableSet
    rw [measure_singleton] at h
    exact measure_eq_zero_iff_ae_notMem.1 h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = if b then 1 else 8 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin 32), T = Finset.univ.filter (fun k => k.val < n) := ⟨_, rfl⟩
  have hcard : T.card = n := by
    rw [hT, hn]
    cases b <;> decide
  unfold compositionLaw
  rw [Measure.map_apply (outcome_meas b) (measurableSet_singleton _)]
  have e : compositionOutcome M A b ⁻¹' {true}
      =ᵐ[tapeLaw.prod (Measure.infinitePi fun _ : Bool => tapeLaw)]
      (fun ω : (ℕ → unitInterval) × (Bool → ℕ → unitInterval) => ω.2 false) ⁻¹'
        (slot ⁻¹' ↑T) := by
    filter_upwards [hae] with ω hω
    have hl : lvl b (ω.2 true) = n := by
      rw [hn]
      unfold lvl
      rw [if_neg hω, if_neg hω]
    apply propext
    show compositionOutcome M A b ω = true ↔ slot (ω.2 false) ∈ T
    rw [outcome, hl, hT]
    simp
  rw [measure_congr e, (mpj false).measure_preimage
    (slot_meas T.measurableSet).nullMeasurableSet, slot_measure, hcard, hn]
  cases b <;> simp

lemma noninteractive : NonInteractiveComposition 2 (Real.log 2) (2 * Real.log 2) 0 := by
  intro Ω _ P Q _ _ h
  have h4 : ENNReal.ofReal (Real.exp (2 * Real.log 2)) = 2 * 2 := by
    rw [two_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, exp_log2]
  have le : ∀ (R S : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (R i)]
      [∀ i, IsProbabilityMeasure (S i)], (∀ i, R i ≤ (2 : ENNReal) • S i) →
      ∀ O : Set (∀ i, Ω i), MeasurableSet O →
        Measure.pi R O ≤ 2 * 2 * Measure.pi S O := by
    intro R S _ _ hRS O hO
    have key : ∀ (U : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (U i)],
        Measure.pi U O = ∫⁻ a, U 1 (Prod.mk a ⁻¹' ((MeasurableEquiv.piFinTwo Ω).symm ⁻¹' O))
          ∂(U 0) := by
      intro U _
      have mp := (measurePreserving_piFinTwo U).symm (MeasurableEquiv.piFinTwo Ω)
      rw [← mp.measure_preimage hO.nullMeasurableSet,
        Measure.prod_apply ((MeasurableEquiv.piFinTwo Ω).symm.measurable hO)]
    rw [key R, key S]
    calc _ ≤ ∫⁻ a, 2 * S 1 (Prod.mk a ⁻¹' ((MeasurableEquiv.piFinTwo Ω).symm ⁻¹' O)) ∂(R 0) :=
          lintegral_mono fun a => by
            have := hRS 1 (Prod.mk a ⁻¹' ((MeasurableEquiv.piFinTwo Ω).symm ⁻¹' O))
            simpa using this
      _ ≤ ∫⁻ a, 2 * S 1 (Prod.mk a ⁻¹' ((MeasurableEquiv.piFinTwo Ω).symm ⁻¹' O))
            ∂((2 : ENNReal) • S 0) := lintegral_mono' (hRS 0) le_rfl
      _ = _ := by
        rw [lintegral_smul_measure, lintegral_const_mul' _ _ (by norm_num), smul_eq_mul,
          mul_assoc]
  have step : ∀ (R S : ∀ i, Measure (Ω i)),
      (∀ i (O : Set (Ω i)), MeasurableSet O → R i O ≤ 2 * S i O) →
      ∀ i, R i ≤ (2 : ENNReal) • S i := by
    intro R S hh i
    refine Measure.le_iff.2 fun O hO => ?_
    simpa using hh i O hO
  have hPQ := step P Q fun i O hO => by
    have := (h i O hO).1
    rwa [exp_log2, ENNReal.ofReal_zero, add_zero] at this
  have hQP := step Q P fun i O hO => by
    have := (h i O hO).2
    rwa [exp_log2, ENNReal.ofReal_zero, add_zero] at this
  intro O hO
  rw [h4, ENNReal.ofReal_zero, add_zero, add_zero]
  exact ⟨le P Q hPQ O hO, le Q P hQP O hO⟩

theorem chk_proposition_3_7 :
    ¬ (∀ {J X Y Z : Type} [DecidableEq J] [MeasurableSpace Z]
    (M : J → Mechanism X Y) (A : Adversary J X Y Z) (s : ℕ) (εt : ℝ)
    (_hDP : ∀ j, IsContinualDP (M j) εt) (_hA : IsSparseComposition M A s),
    (∀ ε δ' : ℝ, NonInteractiveComposition s εt ε δ' →
      PFRelease.Indist (compositionLaw M A false) (compositionLaw M A true) ε δ') ∧
    (∀ δ' : ℝ, 0 < δ' →
      PFRelease.Indist (compositionLaw M A false) (compositionLaw M A true)
        (εt * Real.sqrt (2 * s * Real.log (1 / δ')) +
          s * εt * (Real.exp εt - 1) / (Real.exp εt + 1)) δ')) := by
  intro H
  have hDP : ∀ j, IsContinualDP (M j) (Real.log 2) := by
    intro j
    cases j
    · exact dp1
    · exact dp2
  have h := ((H M A 2 (Real.log 2) hDP sparse).1 _ _ noninteractive {true}
    (measurableSet_singleton _)).1
  have h4 : ENNReal.ofReal (Real.exp (2 * Real.log 2)) = 4 := by
    rw [two_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, exp_log2]
    norm_num
  rw [law, law, h4, ENNReal.ofReal_zero, add_zero] at h
  simp only [Bool.false_eq_true, if_false, if_true, one_mul] at h
  have h0 : ENNReal.ofReal (1 / 32) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]; norm_num
  have : (8 : ENNReal) ≤ 4 :=
    (ENNReal.mul_le_mul_iff_left h0 ENNReal.ofReal_ne_top).1 h
  exact absurd this (by norm_num)

end NodeStableProj.Dev.P37gen
end

theorem solution : type_of% @NodeStableProj.Dev.P37gen.chk_proposition_3_7 := @NodeStableProj.Dev.P37gen.chk_proposition_3_7
