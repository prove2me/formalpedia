-- Prove2me | solution 1 for NodeStableProj.Main.prog_graph_stage
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:22:59.594234+00:00
-- url     : https://prove2.me/submissions/62e243cc-42db-4d00-a3ef-517ecfd98f72

import Mathlib
import Theorems.hex_c0.hex_93.Thm_NodeStableProj_Main_prog_shuffle_spec
import Theorems.hex_dc.hex_4e.Thm_NodeStableProj_Main_prog_relabel_stage
section
/-! A Hoare-style kit for the machine: `To P t k s Q` says that from `s` a state satisfying `Q`
is reached within `k` steps. -/

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {Q Q' : State → Prop} {k : ℕ} {s : State}
  {pc : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ} {M : ℤ → ℝ} {I : ℤ → ℤ} {cur : ℕ}

lemma To.done (h : Q s) : To P t k s Q := ⟨0, Nat.zero_le _, h⟩

lemma To.trans {k1 k2 : ℕ} (h : To P t k1 s Q) (h' : ∀ s', Q s' → To P t k2 s' Q')
    (hk : k1 + k2 ≤ k) : To P t k s Q' := by
  obtain ⟨n, hn, hq⟩ := h
  obtain ⟨m, hm, hq'⟩ := h' _ hq
  refine ⟨m + n, by omega, ?_⟩
  rw [Function.iterate_add_apply]; exact hq'

lemma To.mono {k' : ℕ} (h : To P t k s Q) (hk : k ≤ k') : To P t k' s Q := by
  obtain ⟨n, hn, hq⟩ := h; exact ⟨n, hn.trans hk, hq⟩

lemma To.step1 {s' : State} (hs : step P t s = s') (h : To P t k s' Q) : To P t (k + 1) s Q := by
  obtain ⟨n, hn, hq⟩ := h
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, hs]; exact hq

lemma core_at {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, h]

section
variable {d a b q i : ℕ} {tg : ℕ}

lemma i_iload (h : P[pc]? = some (.iload d a))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (I (Pt a))) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_istore (h : P[pc]? = some (.istore a b))
    (H : To P t k (mk (pc + 1) R Pt M (Function.update I (Pt a) (Pt b)) cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_padd (h : P[pc]? = some (.padd d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a + Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pcopy (h : P[pc]? = some (.core (.pcopy q i)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt i)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pinc (h : P[pc]? = some (.core (.pinc q)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt q + 1)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pjle_t (h : P[pc]? = some (.core (.pjle q i tg))) (hc : Pt q ≤ Pt i)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_f (h : P[pc]? = some (.core (.pjle q i tg))) (hc : ¬ Pt q ≤ Pt i)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

end

end NodeStableProj.ReleaseProg
end

section
/-! The output law: the tape-driven abstract algorithm against Algorithm 5. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main PrivLearn.Generic

/-! ### The probability of a raised flag -/

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-! ### Measurability -/

instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤
instance : DiscreteMeasurableSpace (List (ℕ × ℕ)) := ⟨fun _ => trivial⟩

def AS.tup (σ : AS) := (σ.e, σ.c, σ.f, σ.s, σ.H, σ.a, σ.bad)

instance : MeasurableSpace AS := MeasurableSpace.comap AS.tup inferInstance

variable {α : Type*} [MeasurableSpace α]

/-! ### The noise-driven version of the abstract algorithm -/

variable (D Dh : ℕ) (τ ε : ℝ)

/-! ### Lazy sampling on both sides -/


/-! The noise side. -/

section
variable {V : Finset ℕ} {M : ℕ} (u0 : ↥V) (hM : 0 < M)

end

end NodeStableProj.ReleaseProg
end

section
/-! The whole relabelling program and its run. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The preprocessing -/

lemma natflat_length (es : List (ℕ × ℕ)) : (natflat es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons p l ih => simp only [natflat, List.flatMap_cons] at ih ⊢; simp [ih]; ring

lemma flat_eq (es : List (ℕ × ℕ)) :
    (es.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]) = (natflat es).map (fun v : ℕ => (v : ℤ)) := by
  unfold natflat
  rw [List.map_flatMap]
  rfl

end NodeStableProj.ReleaseProgE
end

section
/-! Specifications of the blocks of the release program's preamble. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

/-! ### Copying a block of cells to a disjoint place -/

lemma mv_spec (hP : At P pc (mvB pc)) (n : ℕ) :
    ∀ (i o : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 31 = 1 → Pt 40 = i → Pt 45 = o →
      Pt 41 = i + n → (o + n ≤ i ∨ i + n ≤ o) →
      To P t (6 * n + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 6) R Pt' M I' cur ∧
        (∀ r, r ≠ 40 → r ≠ 45 → r ≠ 60 → Pt' r = Pt r) ∧
        (∀ k : ℕ, k < n → I' (o + k) = I (i + k)) ∧
        (∀ z, z < o ∨ o + n ≤ z → I' z = I z)) := by
  induction n with
  | zero =>
    intro i o Pt I h31 h40 h45 h41 hio
    refine i_pjle_t (k := 0) (hP 0 (by simp [mvB])) (by rw [h41, h40]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ => rfl, fun k h => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro i o Pt I h31 h40 h45 h41 hio
    push_cast at h41 hio
    refine To.mono (k := (6 * n + 1) + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [mvB])) (by rw [h41, h40]; omega) ?_
    refine i_iload (hP 1 (by simp [mvB])) ?_
    refine i_istore (hP 2 (by simp [mvB])) ?_
    refine i_padd (hP 3 (by simp [mvB])) ?_
    refine i_padd (hP 4 (by simp [mvB])) ?_
    refine i_pjle_t (hP 5 (by simp [mvB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h31, h40, h45]
    generalize hQ : Function.update (Function.update (Function.update Pt 60 (I i)) 40 (i + 1))
      45 (o + 1) = Q
    have low : ∀ r, r ≠ 40 → r ≠ 45 → r ≠ 60 → Q r = Pt r := by
      intro r a b c
      rw [← hQ]
      simp only [Function.update_apply, a, b, c, if_false]
    have w40 : Q 40 = i + 1 := by rw [← hQ]; simp [Function.update_apply]
    have w45 : Q 45 = o + 1 := by rw [← hQ]; simp [Function.update_apply]
    refine (ih (i + 1) (o + 1) Q (Function.update I o (I i))
      (by rw [low 31 (by omega) (by omega) (by omega)]; exact h31) w40 w45
      (by rw [low 41 (by omega) (by omega) (by omega), h41]; ring) (by omega)).trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q3, I3, rfl, F3, a3, keep3⟩ := h
    refine ⟨Q3, I3, rfl, fun r a b c => by rw [F3 r a b c, low r a b c], fun k hk => ?_,
      fun z hz => ?_⟩
    · cases k with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        rw [keep3 o (Or.inl (by omega)), Function.update_self]
      | succ k =>
        have h := a3 k (by omega)
        have e1 : o + 1 + (k : ℤ) = o + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        have e2 : i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e1, e2] at h
        rw [h, Function.update_of_ne (by omega)]
    · push_cast at hz
      rw [keep3 z (by omega), Function.update_of_ne (by omega)]

/-! ### Initialising the shuffle array and the label table -/

lemma arr_spec (hP : At P pc (arrB pc)) (N : ℕ) (A : ℤ) (hA : 4 + (N : ℤ) ≤ A) (K : ℕ) :
    ∀ (i : ℕ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), i + K = N → Pt 23 = i → Pt 18 = N → Pt 21 = A →
      Pt 0 = 0 → Pt 31 = 1 →
      To P t (8 * K + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 8) R Pt' M I' cur ∧
        (∀ r, r ≠ 23 → r ≠ 24 → r ≠ 25 → Pt' r = Pt r) ∧
        (∀ j : ℕ, i ≤ j → j < N → I' (A + j) = j ∧ I' (4 + j) = 0) ∧
        (∀ z : ℤ, (z < 4 + i ∨ 4 + (N : ℤ) ≤ z) → (z < A + i ∨ A + N ≤ z) → I' z = I z)) := by
  induction K with
  | zero =>
    intro i Pt I hi h23 h18 h21 h0 h31
    refine i_pjle_t (k := 0) (hP 0 (by simp [arrB])) (by rw [h18, h23]; omega) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ => rfl, fun j h h' => by omega, fun _ _ _ => rfl⟩
  | succ K ih =>
    intro i Pt I hi h23 h18 h21 h0 h31
    refine To.mono (k := (8 * K + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [arrB])) (by rw [h18, h23]; omega) ?_
    refine i_padd (hP 1 (by simp [arrB])) ?_
    refine i_istore (hP 2 (by simp [arrB])) ?_
    refine i_pset (hP 3 (by simp [arrB])) ?_
    refine i_padd (hP 4 (by simp [arrB])) ?_
    refine i_istore (hP 5 (by simp [arrB])) ?_
    refine i_pinc (hP 6 (by simp [arrB])) ?_
    refine i_pjle_t (hP 7 (by simp [arrB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h0, h21, h23]
    generalize hQ : Function.update (Function.update (Function.update (Function.update Pt 24
      (A + (i : ℤ))) 25 4) 25 (4 + (i : ℤ))) 23 ((i : ℤ) + 1) = Q
    have low : ∀ r, r ≠ 23 → r ≠ 24 → r ≠ 25 → Q r = Pt r := by
      intro r a b c
      rw [← hQ]
      simp only [Function.update_apply, a, b, c, if_false]
    have w23 : Q 23 = ((i + 1 : ℕ) : ℤ) := by
      rw [← hQ]; simp [Function.update_apply]
    generalize hI1 : Function.update (Function.update I (A + (i : ℤ)) i) (4 + (i : ℤ)) 0 = I1
    have v1 : I1 (4 + i) = 0 := by rw [← hI1, Function.update_self]
    have v0 : I1 (A + i) = i := by
      rw [← hI1, Function.update_of_ne (by omega), Function.update_self]
    have k1 : ∀ z, z ≠ A + i → z ≠ 4 + i → I1 z = I z := by
      intro z a b; rw [← hI1, Function.update_of_ne b, Function.update_of_ne a]
    refine (ih (i + 1) Q I1 (by omega) w23
      (by rw [low 18 (by omega) (by omega) (by omega), h18])
      (by rw [low 21 (by omega) (by omega) (by omega), h21])
      (by rw [low 0 (by omega) (by omega) (by omega), h0])
      (by rw [low 31 (by omega) (by omega) (by omega), h31])).trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q3, I3, rfl, F3, a3, keep3⟩ := h
    refine ⟨Q3, I3, rfl, fun r a b c => by rw [F3 r a b c, low r a b c], fun j h1 h2 => ?_,
      fun z h1 h2 => ?_⟩
    · by_cases h : j = i
      · subst h
        rw [keep3 (A + j) (by push_cast; omega) (by push_cast; omega),
          keep3 (4 + j) (by push_cast; omega) (by push_cast; omega), v0, v1]
        exact ⟨rfl, rfl⟩
      · exact a3 j (by omega) h2
    · rw [keep3 z (by push_cast; omega) (by push_cast; omega), k1 z (by omega) (by omega)]

/-! ### The Fisher–Yates loop -/

theorem fy_spec : type_of% @NodeStableProj.Main.prog_shuffle_spec := @NodeStableProj.Main.prog_shuffle_spec

end NodeStableProj.ReleaseProg5
end

section
/-! Shared facts for the preamble of the release program. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

/-! ### The input -/

lemma inL_eq (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) :
    inL D vs es = [(D : ℤ), (vs.length : ℤ), (es.length : ℤ)] ++
      (vs.map (fun v : ℕ => (v : ℤ)) ++ (natflat es).map (fun v : ℕ => (v : ℤ))) := by
  rw [← flat_eq]
  simp [inL, graphCells, ← List.map_eq_flatMap]

lemma in_vert (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (j : ℕ) (hj : j < vs.length) :
    I0f (inL D vs es) (3 + j) = (vs[j] : ℤ) := by
  unfold I0f
  rw [if_pos (by omega), show (3 + (j : ℤ)).toNat = j + 3 by omega, inL_eq,
    List.getD_append_right _ _ _ _ (by simp),
    show j + 3 - [(D : ℤ), (vs.length : ℤ), (es.length : ℤ)].length = j by simp,
    List.getD_append _ _ _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map]

lemma in_edge (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (n : ℕ) (hn : vs.length = n) (j : ℕ)
    (hj : j < (natflat es).length) :
    I0f (inL D vs es) (3 + n + j) = ((natflat es)[j] : ℤ) := by
  unfold I0f
  rw [if_pos (by omega), show (3 + (n : ℤ) + j).toNat = n + j + 3 by omega, inL_eq,
    List.getD_append_right _ _ _ _ (by simp),
    show n + j + 3 - [(D : ℤ), (vs.length : ℤ), (es.length : ℤ)].length = n + j by simp,
    List.getD_append_right _ _ _ _ (by simp [hn]),
    show n + j - (vs.map (fun v : ℕ => (v : ℤ))).length = j by simp [hn],
    List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

/-! ### The second part: the padded graph and the parameters -/

lemma ptr_fr {Pt Pt' : ℕ → ℤ} (h : ∀ r, r ∉ ptrU → Pt r = 0) (l : List ℕ)
    (hl : ∀ y ∈ l, y ∈ ptrU) (f : ∀ r, r ∉ l → Pt' r = Pt r) : ∀ r, r ∉ ptrU → Pt' r = 0 := by
  intro r hr
  rw [f r (fun c => hr (hl r c)), h r hr]

lemma neg_ne (vs : List ℕ) (z : ℤ) (hz : 0 ≤ z) : ∀ v ∈ vs, z ≠ -(v : ℤ) - 1 :=
  fun v _ => by omega

end NodeStableProj.ReleaseProg5
end

section
/-! Preamble: rewriting the edges and restoring the memory. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

theorem relab_B : type_of% @NodeStableProj.Main.prog_relabel_stage := @NodeStableProj.Main.prog_relabel_stage

end NodeStableProj.ReleaseProg5
end

section
/-! Preamble: scratch copy, shuffle array and Fisher-Yates. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

lemma relab_facts (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (n m N : ℕ)
    (hn : vs.length = n) (hm : es.length = m) (S A : ℤ) (hS : S = N + 2 * m + 5)
    (hA : A = S + n + 2 * m) (len : ℕ) (hlen : len = n + 2 * m) (I1 I2 I3 : ℤ → ℤ)
    (keep1 : ∀ z : ℤ, (z < S ∨ S + (len : ℤ) ≤ z) → I1 z = I0f (inL D vs es) z)
    (a1 : ∀ k : ℕ, k < len → I1 (S + k) = I0f (inL D vs es) (3 + k))
    (keep2 : ∀ z : ℤ, (z < 4 + ((0 : ℕ) : ℤ) ∨ 4 + (N : ℤ) ≤ z) →
      (z < A + ((0 : ℕ) : ℤ) ∨ A + N ≤ z) → I2 z = I1 z)
    (sc : ∀ j : ℕ, j < len → I2 (S + j) = I0f (inL D vs es) (3 + j))
    (vS : ∀ j (h : j < vs.length), I2 (S + j) = vs[j])
    (inv : FyInv t vs N S A I2 n I3) :
    (∀ (j : ℕ) (hj : j < (natflat es).length), I3 (S + n + j) = ((natflat es)[j] : ℤ)) ∧
    (∀ j (h : j < vs.length), I3 (S + j) = vs[j]) ∧
    (∀ z : ℤ, z < 4 → (∀ v ∈ vs, z ≠ -(v : ℤ) - 1) → I3 z = I0f (inL D vs es) z) := by
  have hnf : (natflat es).length = 2 * m := by rw [natflat_length, hm]
  set I0 := I0f (inL D vs es) with hI0
  have eI3 : ∀ (j : ℕ) (hj : j < (natflat es).length),
      I3 (S + n + j) = ((natflat es)[j] : ℤ) := by
    intro j hj
    have h1 : 4 + (N : ℤ) ≤ S + n + j := by omega
    have h2 : S + n + (j : ℤ) < A := by omega
    have h3 : (0 : ℤ) ≤ S + n + j := by omega
    have e3 : I3 (S + n + j) = I2 (S + n + j) :=
      inv.keep _ (Or.inr h1) (Or.inl h2) (neg_ne vs _ h3)
    have e : S + n + (j : ℤ) = S + ((n + j : ℕ) : ℤ) := by push_cast; ring
    have e' : (3 : ℤ) + ((n + j : ℕ) : ℤ) = 3 + n + j := by push_cast; ring
    have h4 : n + j < len := by omega
    rw [e3, e, sc (n + j) h4, e', hI0]
    exact in_edge D vs es n hn j hj
  have vS3 : ∀ j (h : j < vs.length), I3 (S + j) = vs[j] := by
    intro j hj
    have h3 : 4 + (N : ℤ) ≤ S + j := by omega
    have h4 : S + (j : ℤ) < A := by omega
    have h5 : (0 : ℤ) ≤ S + j := by omega
    have e3 : I3 (S + j) = I2 (S + j) :=
      inv.keep (S + j) (Or.inr h3) (Or.inl h4) (neg_ne vs _ h5)
    exact e3.trans (vS j hj)
  have unt : ∀ z : ℤ, z < 4 → (∀ v ∈ vs, z ≠ -(v : ℤ) - 1) → I3 z = I0 z := by
    intro z h1 h2
    have h3 : z < A := by omega
    have h4 : z < 4 + ((0 : ℕ) : ℤ) := by simpa using h1
    have h5 : z < A + ((0 : ℕ) : ℤ) := by simpa using h3
    have h6 : z < S := by omega
    rw [inv.keep z (Or.inl h1) (Or.inl h3) h2, keep2 z (Or.inl h4) (Or.inl h5),
      keep1 z (Or.inl h6)]
  exact ⟨eI3, vS3, unt⟩

set_option maxHeartbeats 2000000 in
lemma relab_part (hP : Parts P) (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) (hnd : vs.Nodup)
    (hes : ∀ x ∈ natflat es, x ∈ vs) (n m N : ℕ) (hn : vs.length = n) (hm : es.length = m)
    (hnN : n ≤ N) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (g : PgA D n m N Pt) :
    To P t (39 * n + 40 * m + 8 * N + 40) (mk 57 R Pt M (I0f (inL D vs es)) 1)
      (fun st => ∃ R' Pt' I', st = mk 140 R' Pt' M I' (1 + n) ∧
        (∀ r, r ≠ 7 → r ≠ 9 → R' r = R r) ∧ PgA D n m N Pt' ∧
        (∀ z : ℤ, z < 4 + N + 2 * m → (z < 0 → I' z = 0) ∧ (z = 0 → I' z = D) ∧
          (∀ x < N, z = 4 + x → 0 ≤ I' z ∧ (∀ j (h : j < vs.length), x = qv t N j →
            I' z = vs[j])) ∧
          (∀ j (h : j < (natflat es).length), z = 4 + N + j →
            I' z = psiT t vs N ((natflat es)[j])))) := by
  set I0 := I0f (inL D vs es) with hI0
  have hnf : (natflat es).length = 2 * m := by rw [natflat_length, hm]
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = N + 2 * m + 5 := ⟨_, rfl⟩
  obtain ⟨len, hlen⟩ : ∃ len : ℕ, len = n + 2 * m := ⟨_, rfl⟩
  have g0 : Pt 0 = 0 := g.out 0 (by decide)
  -- scratch pointers
  have s1 : To P t 9 (mk 57 R Pt M I0 1) (fun st => ∃ Q,
      st = mk 66 R Q M I0 1 ∧ Q 19 = S ∧ Q 40 = 3 ∧ Q 41 = 3 + len ∧ Q 45 = S ∧
      (∀ r, r ≠ 22 → r ≠ 19 → r ≠ 40 → r ≠ 41 → r ≠ 45 → Q r = Pt r)) := by
    have h := hP.p57
    refine i_pset (h 0 (by simp [scratchB])) ?_
    refine i_padd (h 1 (by simp [scratchB])) ?_
    refine i_padd (h 2 (by simp [scratchB])) ?_
    refine i_padd (h 3 (by simp [scratchB])) ?_
    refine i_pset (h 4 (by simp [scratchB])) ?_
    refine i_padd (h 5 (by simp [scratchB])) ?_
    refine i_padd (h 6 (by simp [scratchB])) ?_
    refine i_padd (h 7 (by simp [scratchB])) ?_
    refine i_pcopy (h 8 (by simp [scratchB])) (To.done ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩)
    all_goals
      try simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, g.p12, g.p13,
        g.p18]
    · rw [hS]; ring
    · rw [hlen]; push_cast; ring
    · rw [hS]; ring
    · intro r a b c d e; simp only [a, b, c, d, e, if_false]
  refine s1.trans (k2 := 39 * n + 40 * m + 8 * N + 31) (fun st h => ?_) (by omega)
  obtain ⟨Q1, rfl, q19, q40, q41, q45, f1⟩ := h
  have o1 : ∀ r, r ∉ ptrU → Q1 r = 0 := ptr_fr g.out [22, 19, 40, 41, 45] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f1 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  -- copy the input lists
  refine (mv_spec hP.p66 len 3 S Q1 I0
    (by rw [f1 31 (by decide) (by decide) (by decide) (by decide) (by decide), g.p31]) q40 q45 q41
    (Or.inr (by omega))).trans (k2 := 39 * n + 40 * m + 8 * N + 31 - (6 * len + 1))
    (fun st h => ?_) (by omega)
  obtain ⟨Q2, I1, rfl, f2, a1, keep1⟩ := h
  have o2 : ∀ r, r ∉ ptrU → Q2 r = 0 := ptr_fr o1 [40, 45, 60] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f2 r hr.1 hr.2.1 hr.2.2)
  have low2 : ∀ r, r ≠ 22 → r ≠ 19 → r ≠ 40 → r ≠ 41 → r ≠ 45 → r ≠ 60 → Q2 r = Pt r :=
    fun r a b c d e f => by rw [f2 r c e f, f1 r a b c d e]
  have a19 : Q2 19 = S := by rw [f2 19 (by decide) (by decide) (by decide), q19]
  -- indices
  have s3 : To P t 4 (mk 72 R Q2 M I1 1) (fun st => ∃ Q,
      st = mk 76 R Q M I1 1 ∧ Q 20 = S + n ∧ Q 21 = S + n + 2 * m ∧ Q 23 = 0 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 23 → Q r = Q2 r)) := by
    have h := hP.p72
    have a12 : Q2 12 = n := by
      rw [low2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g.p12]
    have a13 : Q2 13 = m := by
      rw [low2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g.p13]
    refine i_padd (h 0 (by simp [idxB])) ?_
    refine i_padd (h 1 (by simp [idxB])) ?_
    refine i_padd (h 2 (by simp [idxB])) ?_
    refine i_pset (h 3 (by simp [idxB])) (To.done ⟨_, rfl, ?_, ?_, ?_, ?_⟩)
    all_goals
      try simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, a19, a12, a13]
    · ring
    · intro r a b c; simp only [a, b, c, if_false]
  have e72 : (66 : ℕ) + 6 = 72 := rfl
  rw [e72]
  refine s3.trans (k2 := 39 * n + 40 * m + 8 * N + 31 - (6 * len + 1) - 4) (fun st h => ?_)
    (by omega)
  obtain ⟨Q3, rfl, q20, q21, q23, f3⟩ := h
  have o3 : ∀ r, r ∉ ptrU → Q3 r = 0 := ptr_fr o2 [20, 21, 23] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f3 r hr.1 hr.2.1 hr.2.2)
  have low3 : ∀ r, r ≠ 19 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 40 → r ≠ 41 → r ≠ 45 →
      r ≠ 60 → Q3 r = Pt r := fun r a b c d e f g' h i => by
    rw [f3 r b c e, low2 r d a f g' h i]
  have b19 : Q3 19 = S := by rw [f3 19 (by decide) (by decide) (by decide), a19]
  set A : ℤ := S + n + 2 * m with hA
  -- the shuffle array and the label table
  refine (arr_spec hP.p76 N A (by omega) N 0 Q3 I1 (by omega) (by rw [q23]; rfl)
    (by rw [low3 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g.p18]) q21
    (by rw [low3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g0])
    (by rw [low3 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g.p31])).trans
    (k2 := 39 * n + 40 * m + 8 * N + 31 - (6 * len + 1) - 4 - (8 * N + 1)) (fun st h => ?_)
    (by omega)
  obtain ⟨Q4, I2, rfl, f4, a2, keep2⟩ := h
  have o4 : ∀ r, r ∉ ptrU → Q4 r = 0 := ptr_fr o3 [23, 24, 25] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f4 r hr.1 hr.2.1 hr.2.2)
  have e84 : (76 : ℕ) + 8 = 84 := rfl
  rw [e84]
  refine To.mono (k := (39 * n + 40 * m + 8 * N + 31 - (6 * len + 1) - 4 - (8 * N + 1) - 1) + 1)
    ?_ (by omega)
  refine i_pset (hP.p84 0 (by simp)) ?_
  generalize hQ5 : Function.update Q4 23 0 = Q5
  have f5 : ∀ r, r ≠ 23 → Q5 r = Q4 r := fun r a => by rw [← hQ5, Function.update_of_ne a]
  have o5 : ∀ r, r ∉ ptrU → Q5 r = 0 := ptr_fr o4 [23] (by decide)
    (fun r hr => f5 r (by simpa using hr))
  have low5 : ∀ r, r ≠ 19 → r ≠ 20 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 25 → r ≠ 40 →
      r ≠ 41 → r ≠ 45 → r ≠ 60 → Q5 r = Pt r := fun r a b c d e f g' h i j k => by
    rw [f5 r e, f4 r e f g', low3 r a b c d e h i j k]
  have c19 : Q5 19 = S := by
    rw [f5 19 (by decide), f4 19 (by decide) (by decide) (by decide), b19]
  have c20 : Q5 20 = S + n := by
    rw [f5 20 (by decide), f4 20 (by decide) (by decide) (by decide), q20]
  have c21 : Q5 21 = A := by
    rw [f5 21 (by decide), f4 21 (by decide) (by decide) (by decide), q21]
  have c12 : Q5 12 = n := by
    rw [low5 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g.p12]
  have c18 : Q5 18 = N := by
    rw [low5 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g.p18]
  have c0 : Q5 0 = 0 := by
    rw [low5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g0]
  have c31 : Q5 31 = 1 := by
    rw [low5 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g.p31]
  -- contents of the scratch area
  have sc : ∀ j : ℕ, j < len → I2 (S + j) = I0 (3 + j) := by
    intro j hj
    rw [keep2 _ (Or.inr (by omega)) (Or.inl (by omega)), a1 j hj]
  have vS : ∀ j (h : j < vs.length), I2 (S + j) = vs[j] := by
    intro j hj
    rw [sc j (by omega), hI0]
    exact in_vert D vs es j hj
  have inv0 : FyInv t vs N S A I2 0 I2 := by
    refine ⟨fun x hx => ?_, fun j _ h => by omega, fun x hx _ => ?_, fun _ _ _ _ => rfl⟩
    · exact (a2 x (by omega) hx).1
    · exact (a2 x (by omega) hx).2
  refine (fy_spec hP.p85 vs hnd n N hn hnN S A (by omega) (by omega) I2 vS n 0 R Q5 I2
    (by omega) (by rw [← hQ5, Function.update_self]; rfl) c12 c18 c19 c21 c0 c31 inv0).trans
    (k2 := 7 * n + 28 * m + 20) (fun st h => ?_) (by omega)
  obtain ⟨R6, Q6, I3, rfl, fr6, f6, k31, k32, inv⟩ := h
  have o6 : ∀ r, r ∉ ptrU → Q6 r = 0 := by
    intro r hr
    by_cases h : r < 23 ∨ 36 < r
    · rw [f6 r h, o5 r hr]
    · have : ∀ y, 23 ≤ y → y ≤ 36 → y ∈ ptrU := by
        intro y h1 h2
        interval_cases y <;> decide
      exact absurd (this r (by omega) (by omega)) hr
  have d19 : Q6 19 = S := by rw [f6 19 (by omega), c19]
  have d20 : Q6 20 = S + n := by rw [f6 20 (by omega), c20]
  have d21 : Q6 21 = A := by rw [f6 21 (by omega), c21]
  have d18 : Q6 18 = N := by rw [f6 18 (by omega), c18]
  have d0 : Q6 0 = 0 := by rw [f6 0 (by omega), c0]
  have d31 : Q6 31 = 1 := by rw [k31, c31]
  have d32 : Q6 32 = 2 := by
    rw [k32, low5 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g.p32]
  have low6 : ∀ r, r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 18 → Q6 r = Pt r := by
    intro r hr
    rw [f6 r (by omega), low5 r (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨eI3, vS3, unt⟩ := relab_facts D vs es n m N hn hm S A hS hA len hlen I1 I2 I3
    keep1 a1 keep2 sc vS inv
  have e111 : (85 : ℕ) + 26 = 111 := rfl
  rw [e111]
  refine (relab_B hP D vs es hes n m N hn hm S A hS hA I2 I3 inv hnf eI3 vS3 unt R6 Q6 d19
    d20 d21 d18 d0 d31 o6).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
  obtain ⟨Q12, I6, rfl, p31, p32, plow, o12, cells'⟩ := h
  refine ⟨R6, Q12, I6, rfl, fr6, ⟨?_, ?_, ?_, ?_, p31, ?_, o12⟩, cells'⟩
  · rw [plow 11 (by omega), low6 11 (by omega), g.p11]
  · rw [plow 12 (by omega), low6 12 (by omega), g.p12]
  · rw [plow 13 (by omega), low6 13 (by omega), g.p13]
  · rw [plow 18 (by omega), low6 18 (by omega), g.p18]
  · rw [p32, d32]

end NodeStableProj.ReleaseProg5
end

section
/-! The laws of the random choices read from the tape: the head of the tape, inversion sampling
and the Fisher–Yates indices. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main MeasureTheory
open scoped ENNReal unitInterval

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

end NodeStableProj.ReleaseProg5
end

theorem solution : type_of% @NodeStableProj.ReleaseProg5.relab_part := @NodeStableProj.ReleaseProg5.relab_part
