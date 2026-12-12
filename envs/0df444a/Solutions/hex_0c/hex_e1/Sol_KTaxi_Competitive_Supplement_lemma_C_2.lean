-- Prove2me | solution 1 for KTaxi.Competitive.Supplement.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T02:11:03.10058+00:00
-- url     : https://prove2.me/submissions/77ff4cdb-1b58-41a6-8f34-30488efde503

import Mathlib
import Definitions.hex_33.hex_17.Def_KTaxi_Competitive_Supplement_Memoryless

open scoped ENNReal NNReal

namespace KTaxi.Competitive.Supplement

theorem locations_const (w : ℝ) : locations (fun _ : Fin 2 => w) = {w, w} := by
  rw [locations]
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

theorem free_nil (u v : ℝ) : Free u v [] := by
  refine ⟨fun _ => 0, ?_⟩
  simp [scheduleCost]

theorem free_cons_intro_left {u v : ℝ} {q : ℝ × ℝ} {qs : List (ℝ × ℝ)}
    (hq : q.1 = u) (h : Free q.2 v qs) : Free u v (q :: qs) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨Fin.cons 0 b, ?_⟩
  have hupd : Function.update (fun i : Fin 2 => if i = 0 then u else v) (0 : Fin 2) q.2
      = (fun i : Fin 2 => if i = 0 then q.2 else v) := by
    funext i
    fin_cases i <;> simp
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.zip_cons_cons]
  rw [scheduleCost, hupd, ← hq]
  simp [hb]

theorem free_cons_intro_right {u v : ℝ} {q : ℝ × ℝ} {qs : List (ℝ × ℝ)}
    (hq : q.1 = v) (h : Free u q.2 qs) : Free u v (q :: qs) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨Fin.cons 1 b, ?_⟩
  have hupd : Function.update (fun i : Fin 2 => if i = 0 then u else v) (1 : Fin 2) q.2
      = (fun i : Fin 2 => if i = 0 then u else q.2) := by
    funext i
    fin_cases i <;> simp
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.zip_cons_cons]
  rw [scheduleCost, hupd, ← hq]
  simp [hb]

theorem free_cons_elim {u v : ℝ} {q : ℝ × ℝ} {qs : List (ℝ × ℝ)}
    (h : Free u v (q :: qs)) :
    (q.1 = u ∧ Free q.2 v qs) ∨ (q.1 = v ∧ Free u q.2 qs) := by
  obtain ⟨a, ha⟩ := h
  simp only [List.ofFn_succ, List.zip_cons_cons] at ha
  rw [scheduleCost] at ha
  obtain ⟨h1, h2⟩ := add_eq_zero.mp ha
  have hcases : a 0 = 0 ∨ a 0 = 1 := by
    have hlt := (a 0).isLt
    have hv : (a 0).val = 0 ∨ (a 0).val = 1 := by omega
    cases hv with
    | inl hv => exact Or.inl (Fin.ext hv)
    | inr hv => exact Or.inr (Fin.ext hv)
  cases hcases with
  | inl h0 =>
    left
    have hupd : Function.update (fun i : Fin 2 => if i = 0 then u else v) (0 : Fin 2) q.2
        = (fun i : Fin 2 => if i = 0 then q.2 else v) := by
      funext i
      fin_cases i <;> simp
    rw [h0] at h1 h2
    have hq1 : u = q.1 := by
      have h1' := edist_eq_zero.mp h1
      simpa using h1'
    refine ⟨hq1.symm, ⟨fun i => a i.succ, ?_⟩⟩
    rwa [hupd] at h2
  | inr h0 =>
    right
    have hupd : Function.update (fun i : Fin 2 => if i = 0 then u else v) (1 : Fin 2) q.2
        = (fun i : Fin 2 => if i = 0 then u else q.2) := by
      funext i
      fin_cases i <;> simp
    rw [h0] at h1 h2
    have hq1 : v = q.1 := by
      have h1' := edist_eq_zero.mp h1
      simpa using h1'
    refine ⟨hq1.symm, ⟨fun i => a i.succ, ?_⟩⟩
    rwa [hupd] at h2

theorem free_symm {qs : List (ℝ × ℝ)} {u v : ℝ} (h : Free u v qs) : Free v u qs := by
  induction qs generalizing u v with
  | nil => exact free_nil v u
  | cons q qs ih =>
    cases free_cons_elim h with
    | inl hc =>
      exact free_cons_intro_right hc.1 (ih hc.2)
    | inr hc =>
      exact free_cons_intro_left hc.1 (ih hc.2)

theorem lazy_step (A : MemorylessPolicy) (X : Multiset ℝ) (q : ℝ × ℝ)
    (qs : List (ℝ × ℝ)) (hcard : X.card = 2) (hmem : q.1 ∈ X) :
    memorylessCost A X (q :: qs) = memorylessCost A ((X.erase q.1).cons q.2) qs := by
  rw [memorylessCost, A.lazy X q hcard hmem]
  simp [PMF.pure_apply]

theorem pair_erase_left_cons (u v s : ℝ) :
    (({u, v} : Multiset ℝ).erase u).cons s = {s, v} := by
  simp [Multiset.insert_eq_cons, Multiset.erase_cons_head]

theorem pair_erase_right_cons (u v s : ℝ) :
    (({u, v} : Multiset ℝ).erase v).cons s = {u, s} := by
  by_cases h : u = v
  · subst h
    rw [pair_erase_left_cons, Multiset.pair_comm]
  · have herase : (({u, v} : Multiset ℝ).erase v) = {u} := by
      rw [Multiset.insert_eq_cons, Multiset.erase_cons_tail _ h]
      simp
    rw [herase]
    exact Multiset.pair_comm s u

theorem cost_pair_free (A : MemorylessPolicy) :
    ∀ (qs : List (ℝ × ℝ)) (u v : ℝ), Free u v qs →
      memorylessCost A ({u, v} : Multiset ℝ) qs = 0 := by
  intro qs
  induction qs with
  | nil =>
    intro u v _
    simp [memorylessCost]
  | cons q qs ih =>
    intro u v h
    cases free_cons_elim h with
    | inl hc =>
      rw [lazy_step A ({u, v} : Multiset ℝ) q qs (by simp) (by rw [hc.1]; simp),
        hc.1, pair_erase_left_cons]
      exact ih q.2 v hc.2
    | inr hc =>
      rw [lazy_step A ({u, v} : Multiset ℝ) q qs (by simp) (by rw [hc.1]; simp),
        hc.1, pair_erase_right_cons]
      exact ih u q.2 hc.2

theorem law_eq_zero_of_not_mem (A : MemorylessPolicy) {u v : ℝ} (q : ℝ × ℝ)
    {a : ℝ} (ha : a ∉ ({u, v} : Finset ℝ)) : A.law ({u, v} : Multiset ℝ) q a = 0 := by
  by_contra hne
  have hmem := A.supported ({u, v} : Multiset ℝ) q a (by simp) hne
  apply ha
  have hmem' : a = u ∨ a = v := by simpa using hmem
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hmem'

theorem pair_step (A : MemorylessPolicy) {u v : ℝ} (huv : u ≠ v) (q : ℝ × ℝ)
    (τ : List (ℝ × ℝ)) :
    memorylessCost A ({u, v} : Multiset ℝ) (q :: τ) =
      (A.law ({u, v} : Multiset ℝ) q u : ℝ≥0∞) *
        (edist u q.1 + memorylessCost A ((({u, v} : Multiset ℝ).erase u).cons q.2) τ) +
      (A.law ({u, v} : Multiset ℝ) q v : ℝ≥0∞) *
        (edist v q.1 + memorylessCost A ((({u, v} : Multiset ℝ).erase v).cons q.2) τ) := by
  rw [memorylessCost, tsum_eq_sum (s := ({u, v} : Finset ℝ)) ?_, Finset.sum_pair huv]
  intro a ha
  rw [law_eq_zero_of_not_mem A q ha]
  simp

theorem law_pair_add (A : MemorylessPolicy) {u v : ℝ} (huv : u ≠ v) (q : ℝ × ℝ) :
    A.law ({u, v} : Multiset ℝ) q u + A.law ({u, v} : Multiset ℝ) q v = 1 := by
  have htsum : ∑' a : ℝ, A.law ({u, v} : Multiset ℝ) q a = 1 :=
    (A.law ({u, v} : Multiset ℝ) q).2.tsum_eq
  rw [tsum_eq_sum (s := ({u, v} : Finset ℝ)) (fun a ha => law_eq_zero_of_not_mem A q ha),
    Finset.sum_pair huv] at htsum
  exact htsum


end KTaxi.Competitive.Supplement

open KTaxi.Competitive.Supplement

/-- Lemma C.2, PDF p. 24. The same p satisfies both comparisons for the actual
oriented supremum. By C.1 (under precisely these inherited hypotheses) it is finite;
ENNReal retains its value without any premature toReal conversion. -/
theorem solution (A : MemorylessPolicy) (x₀ : Fin 2 → ℝ) (ρ β : ℝ≥0)
    (hρ : 1 ≤ ρ) (hcomp : ObliviousCompetitive A x₀ ρ β)
    (x y z : ℝ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ p : ℝ≥0, p ≤ 1 ∧
      (p : ℝ≥0∞) * edist x y + ((1 - p : ℝ≥0) : ℝ≥0∞) *
        (edist z y + discrepancy A x z) ≤ discrepancy A x y ∧
      ((1 - p : ℝ≥0) : ℝ≥0∞) * edist z y + (p : ℝ≥0∞) *
        (edist x y + discrepancy A z x) ≤ discrepancy A z y := by
  set p := (A.law ({x, z} : Multiset ℝ) (y, z) x).toNNReal with hp_def
  have hne_of_le_one : ∀ a : ℝ, A.law ({x, z} : Multiset ℝ) (y, z) a ≠ ⊤ :=
    fun a => (lt_of_le_of_lt (PMF.coe_le_one _ a) ENNReal.one_lt_top).ne
  have hp_le : p ≤ 1 := by
    rw [hp_def, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (hne_of_le_one x), ENNReal.coe_one]
    exact PMF.coe_le_one _ _
  have hsum : p + (A.law ({x, z} : Multiset ℝ) (y, z) z).toNNReal = 1 := by
    apply ENNReal.coe_inj.mp
    rw [hp_def, ENNReal.coe_add, ENNReal.coe_toNNReal (hne_of_le_one x),
      ENNReal.coe_toNNReal (hne_of_le_one z), ENNReal.coe_one]
    exact law_pair_add A hxz (y, z)
  have hlawz : (A.law ({x, z} : Multiset ℝ) (y, z) z).toNNReal = 1 - p := by
    have h1 : (1 : ℝ≥0) = (A.law ({x, z} : Multiset ℝ) (y, z) z).toNNReal + p := by
      rw [← hsum, add_comm]
    exact (tsub_eq_of_eq_add h1).symm
  have hcoe : ∀ a : ℝ,
      (((A.law ({x, z} : Multiset ℝ) (y, z) a).toNNReal : ℝ≥0) : ℝ≥0∞) =
        A.law ({x, z} : Multiset ℝ) (y, z) a :=
    fun a => ENNReal.coe_toNNReal (hne_of_le_one a)
  refine ⟨p, hp_le, ?_, ?_⟩
  · haveI : Nonempty {qs : List (ℝ × ℝ) // Free x z qs} := ⟨⟨[], free_nil x z⟩⟩
    have hper : ∀ τu : {qs : List (ℝ × ℝ) // Free x z qs},
        (p : ℝ≥0∞) * edist x y + ((1 - p : ℝ≥0) : ℝ≥0∞) *
          (edist z y + memorylessCost A ({x, x} : Multiset ℝ) τu.val) ≤
          discrepancy A x y := by
      intro τu
      set τ1 := (z, x) :: τu.val with hτ1
      have hcost_zz : memorylessCost A ({z, z} : Multiset ℝ) τ1 = 0 := by
        rw [hτ1, lazy_step A ({z, z} : Multiset ℝ) (z, x) τu.val (by simp) (by simp),
          pair_erase_left_cons]
        exact cost_pair_free A τu.val x z τu.property
      have hcost_xz : memorylessCost A ({x, z} : Multiset ℝ) τ1 =
          memorylessCost A ({x, x} : Multiset ℝ) τu.val := by
        rw [hτ1, lazy_step A ({x, z} : Multiset ℝ) (z, x) τu.val (by simp) (by simp),
          pair_erase_right_cons]
      have hcfg1 : (({x, x} : Multiset ℝ).erase x).cons z = {x, z} := by
        rw [pair_erase_left_cons, Multiset.pair_comm]
      have hfree1 : Free x y ((x, z) :: (y, z) :: τ1) := by
        refine free_cons_intro_left rfl ?_
        refine free_cons_intro_right rfl ?_
        rw [hτ1]
        exact free_cons_intro_left rfl τu.property
      have hcost1 : memorylessCost A ({x, x} : Multiset ℝ) ((x, z) :: (y, z) :: τ1) =
          (p : ℝ≥0∞) * edist x y + ((1 - p : ℝ≥0) : ℝ≥0∞) *
            (edist z y + memorylessCost A ({x, x} : Multiset ℝ) τu.val) := by
        rw [lazy_step A ({x, x} : Multiset ℝ) (x, z) ((y, z) :: τ1) (by simp) (by simp),
          hcfg1, pair_step A hxz (y, z) τ1, pair_erase_left_cons, pair_erase_right_cons,
          hcost_zz, hcost_xz, ← hcoe x, ← hcoe z, hlawz, ← hp_def]
        simp [mul_add]
      have hle : memorylessCost A ({x, x} : Multiset ℝ) ((x, z) :: (y, z) :: τ1) ≤
          discrepancy A x y := by
        have h := le_iSup
          (fun qs : {qs : List (ℝ × ℝ) // Free x y qs} =>
            memorylessCost A (locations (fun _ => x)) qs.val)
          ⟨(x, z) :: (y, z) :: τ1, hfree1⟩
        rw [locations_const] at h
        exact h
      rwa [hcost1] at hle
    have hsup := iSup_le hper
    have hdisc : discrepancy A x z =
        ⨆ τu : {qs : List (ℝ × ℝ) // Free x z qs},
          memorylessCost A ({x, x} : Multiset ℝ) τu.val := by
      simp only [discrepancy, locations_const]
    have heq : (⨆ τu : {qs : List (ℝ × ℝ) // Free x z qs},
          (p : ℝ≥0∞) * edist x y + ((1 - p : ℝ≥0) : ℝ≥0∞) *
            (edist z y + memorylessCost A ({x, x} : Multiset ℝ) τu.val)) =
        (p : ℝ≥0∞) * edist x y + ((1 - p : ℝ≥0) : ℝ≥0∞) *
          (edist z y + discrepancy A x z) := by
      have hbody : ∀ τu : {qs : List (ℝ × ℝ) // Free x z qs},
          (p : ℝ≥0∞) * edist x y + ((1 - p : ℝ≥0) : ℝ≥0∞) *
              (edist z y + memorylessCost A ({x, x} : Multiset ℝ) τu.val) =
            ((p : ℝ≥0∞) * edist x y + ((1 - p : ℝ≥0) : ℝ≥0∞) * edist z y) +
              ((1 - p : ℝ≥0) : ℝ≥0∞) * memorylessCost A ({x, x} : Multiset ℝ) τu.val :=
        fun τu => by ring
      simp_rw [hbody]
      rw [← ENNReal.add_iSup, ← ENNReal.mul_iSup, ← hdisc]
      ring
    rwa [heq] at hsup
  · haveI : Nonempty {qs : List (ℝ × ℝ) // Free z x qs} := ⟨⟨[], free_nil z x⟩⟩
    have hper : ∀ τv : {qs : List (ℝ × ℝ) // Free z x qs},
        ((1 - p : ℝ≥0) : ℝ≥0∞) * edist z y + (p : ℝ≥0∞) *
          (edist x y + memorylessCost A ({z, z} : Multiset ℝ) τv.val) ≤
          discrepancy A z y := by
      intro τv
      have hfree_xz : Free x z τv.val := free_symm τv.property
      have hcost_xz : memorylessCost A ({x, z} : Multiset ℝ) τv.val = 0 :=
        cost_pair_free A τv.val x z hfree_xz
      have hfree2 : Free z y ((z, x) :: (y, z) :: τv.val) := by
        refine free_cons_intro_left rfl ?_
        refine free_cons_intro_right rfl ?_
        exact hfree_xz
      have hcost2 : memorylessCost A ({z, z} : Multiset ℝ) ((z, x) :: (y, z) :: τv.val) =
          ((1 - p : ℝ≥0) : ℝ≥0∞) * edist z y + (p : ℝ≥0∞) *
            (edist x y + memorylessCost A ({z, z} : Multiset ℝ) τv.val) := by
        rw [lazy_step A ({z, z} : Multiset ℝ) (z, x) ((y, z) :: τv.val) (by simp) (by simp),
          pair_erase_left_cons, pair_step A hxz (y, z) τv.val, pair_erase_left_cons,
          pair_erase_right_cons, hcost_xz, ← hcoe x, ← hcoe z, hlawz, ← hp_def]
        ring
      have hle : memorylessCost A ({z, z} : Multiset ℝ) ((z, x) :: (y, z) :: τv.val) ≤
          discrepancy A z y := by
        have h := le_iSup
          (fun qs : {qs : List (ℝ × ℝ) // Free z y qs} =>
            memorylessCost A (locations (fun _ => z)) qs.val)
          ⟨(z, x) :: (y, z) :: τv.val, hfree2⟩
        rw [locations_const] at h
        exact h
      rwa [hcost2] at hle
    have hsup := iSup_le hper
    have hdisc : discrepancy A z x =
        ⨆ τv : {qs : List (ℝ × ℝ) // Free z x qs},
          memorylessCost A ({z, z} : Multiset ℝ) τv.val := by
      simp only [discrepancy, locations_const]
    have heq : (⨆ τv : {qs : List (ℝ × ℝ) // Free z x qs},
          ((1 - p : ℝ≥0) : ℝ≥0∞) * edist z y + (p : ℝ≥0∞) *
            (edist x y + memorylessCost A ({z, z} : Multiset ℝ) τv.val)) =
        ((1 - p : ℝ≥0) : ℝ≥0∞) * edist z y + (p : ℝ≥0∞) *
          (edist x y + discrepancy A z x) := by
      have hbody : ∀ τv : {qs : List (ℝ × ℝ) // Free z x qs},
          ((1 - p : ℝ≥0) : ℝ≥0∞) * edist z y + (p : ℝ≥0∞) *
              (edist x y + memorylessCost A ({z, z} : Multiset ℝ) τv.val) =
            (((1 - p : ℝ≥0) : ℝ≥0∞) * edist z y + (p : ℝ≥0∞) * edist x y) +
              (p : ℝ≥0∞) * memorylessCost A ({z, z} : Multiset ℝ) τv.val :=
        fun τv => by ring
      simp_rw [hbody]
      rw [← ENNReal.add_iSup, ← ENNReal.mul_iSup, ← hdisc]
      ring
    rwa [heq] at hsup
