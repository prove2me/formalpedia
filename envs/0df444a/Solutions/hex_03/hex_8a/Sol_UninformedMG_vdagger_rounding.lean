-- Prove2me | solution 1 for UninformedMG.vdagger_rounding
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:27:26.792152+00:00
-- url     : https://prove2.me/submissions/43bbbca7-5485-40b0-b057-1acf0df9c626

import Mathlib
import Definitions.hex_d2.hex_d7.Def_UninformedMG_grid
import Definitions.hex_cb.hex_09.Def_UninformedMG_potQ
import Definitions.hex_8c.hex_9c.Def_UninformedMG_vdagger

section
namespace UninformedMG

namespace Dev.Vd

variable {H K : ℕ} {G : Game H}

lemma emp_last (ν : Fin K → OPolicy G) (s : G.St (Fin.last H)) :
    empValue G ν (Fin.last H) s = 0 := by
  unfold empValue
  rw [Fin.reverseInduction_last]

lemma emp_castSucc (ν : Fin K → OPolicy G) (i : Fin H) (s : G.St i.castSucc) :
    empValue G ν i.castSucc s = ⨅ x : stdSimplex ℝ (G.Act i),
      ⨆ j : Fin K, stageVal G i x.1 (ν j i s) (empValue G ν i.succ) s := by
  conv_lhs => unfold empValue
  rw [Fin.reverseInduction_castSucc]
  rfl

lemma vd_last (ν : Fin K → OPolicy G) (μe : LPolicy G) (s : G.St (Fin.last H)) :
    vdagger G ν μe (Fin.last H) s = 0 := by
  unfold vdagger
  rw [Fin.reverseInduction_last]

lemma vd_castSucc (ν : Fin K → OPolicy G) (μe : LPolicy G) (i : Fin H) (s : G.St i.castSucc) :
    vdagger G ν μe i.castSucc s = if i.val = 0 then 0 else
      (⌈(H : ℝ) * K * ⨆ j : Fin K, normStage G i (μe i s) (ν j i s) (vdagger G ν μe i.succ) s⌉ : ℝ)
        / ((H : ℝ) * K) := by
  conv_lhs => unfold vdagger
  rw [Fin.reverseInduction_castSucc]
  rfl

/-- Averages of a bounded quantity over a product of distributions. -/
lemma avg_le {α β : Type} [Fintype α] [Fintype β] {x : α → ℝ} {y : β → ℝ}
    (hx : x ∈ stdSimplex ℝ α) (hy : y ∈ stdSimplex ℝ β) {f g : α → β → ℝ} {c : ℝ}
    (h : ∀ a b, f a b ≤ g a b + c) :
    ∑ a, ∑ b, x a * y b * f a b ≤ (∑ a, ∑ b, x a * y b * g a b) + c := by
  have e : ∑ a, ∑ b, x a * y b * (g a b + c) = (∑ a, ∑ b, x a * y b * g a b) + c := by
    have hc : ∑ a, ∑ b, x a * y b * c = c := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hy.2, one_mul, hx.2]
    simp only [mul_add, Finset.sum_add_distrib, hc]
  rw [← e]
  exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
    mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (hx.1 a) (hy.1 b))))

lemma PV_le {i : Fin H} {f g : G.St i.succ → ℝ} {c : ℝ} (h : ∀ s', f s' ≤ g s' + c)
    (s : G.St i.castSucc) (a : G.Act i) (b : G.Opp i) :
    PV G i f s a b ≤ PV G i g s a b + c := by
  unfold PV
  have e : ∑ s', G.trans i s a b s' * (g s' + c) = (∑ s', G.trans i s a b s' * g s') + c := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, G.trans_sum, one_mul]
  rw [← e]
  exact Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (h s') (G.trans_nonneg _ _ _ _ _))

lemma PV_bounds {i : Fin H} {f : G.St i.succ → ℝ} {c : ℝ} (h0 : ∀ s', 0 ≤ f s')
    (h : ∀ s', f s' ≤ c) (s : G.St i.castSucc) (a : G.Act i) (b : G.Opp i) :
    0 ≤ PV G i f s a b ∧ PV G i f s a b ≤ c := by
  refine ⟨Finset.sum_nonneg (fun s' _ => mul_nonneg (G.trans_nonneg _ _ _ _ _) (h0 s')), ?_⟩
  have := PV_le (G := G) (i := i) (f := f) (g := fun _ => 0) (c := c)
    (fun s' => by simpa using h s') s a b
  simpa [PV] using this

end Dev.Vd

open Dev.Vd in
theorem chk_vdagger_rounding {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H)
    (ν : Fin K → OPolicy G) (hν : ∀ j, IsOPolicy G (ν j)) :
    (∃ μe : LPolicy G, IsLPolicy G μe ∧ ∀ (h : Fin H) s,
      ⨆ j : Fin K, stageVal G h (μe h s) (ν j h s) (empValue G ν h.succ) s =
        empValue G ν h.castSucc s) ∧
    ∀ μe : LPolicy G, IsLPolicy G μe → (∀ (h : Fin H) s,
      ⨆ j : Fin K, stageVal G h (μe h s) (ν j h s) (empValue G ν h.succ) s =
        empValue G ν h.castSucc s) →
      (∃ n : GridPt G K, gridVal G K n = vdagger G ν μe) ∧
      (∀ (h : Fin (H + 1)) (s : G.St h), 0 < h.val →
        0 ≤ vdagger G ν μe h s - empValue G ν h s / (H : ℝ) ∧
        vdagger G ν μe h s - empValue G ν h s / (H : ℝ) ≤ ((H : ℝ) - h.val) / ((H : ℝ) * K)) ∧
      (∀ (k : Fin K) (h : Fin H) (s : G.St h.castSucc), 0 < h.val →
        ∑ a, μe h s a * Ytab G (ν k) (vdagger G ν μe) h s a ≤ vdagger G ν μe h.castSucc s) ∧
      (∀ (k : Fin K) (h : Fin H), h.val = 0 → ∀ s : G.St h.castSucc,
        ∑ a, μe h s a * Ytab G (ν k) (vdagger G ν μe) h s a ≤
          empValue G ν h.castSucc s / (H : ℝ) + ((H : ℝ) - 1) / ((H : ℝ) * K)) := by
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hHr : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hKr : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hHK : (0:ℝ) < (H:ℝ) * K := mul_pos hHr hKr
  constructor
  · have : ∀ (h : Fin H) (s : G.St h.castSucc), ∃ x : G.Act h → ℝ, x ∈ stdSimplex ℝ (G.Act h) ∧
        ⨆ j : Fin K, stageVal G h x (ν j h s) (empValue G ν h.succ) s =
          empValue G ν h.castSucc s := by
      intro h s
      set F : (G.Act h → ℝ) → ℝ :=
        fun x => ⨆ j : Fin K, stageVal G h x (ν j h s) (empValue G ν h.succ) s with hF
      have hcont : Continuous F := by
        have e : F = fun x => Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin K => stageVal G h x (ν j h s) (empValue G ν h.succ) s) := by
          funext x
          rw [Finset.sup'_univ_eq_ciSup]
        rw [e]
        refine Continuous.finset_sup'_apply _ (fun j _ => ?_)
        unfold stageVal
        fun_prop
      have hne' : (stdSimplex ℝ (G.Act h)).Nonempty := by
        obtain ⟨a⟩ := (inferInstance : Nonempty (G.Act h))
        exact ⟨_, single_mem_stdSimplex ℝ a⟩
      obtain ⟨x, hx, hmin⟩ := (isCompact_stdSimplex ℝ (G.Act h)).exists_isMinOn hne'
        hcont.continuousOn
      refine ⟨x, hx, ?_⟩
      rw [emp_castSucc]
      have : Nonempty (stdSimplex ℝ (G.Act h)) := ⟨⟨x, hx⟩⟩
      change F x = ⨅ y : stdSimplex ℝ (G.Act h), F y.1
      refine le_antisymm (le_ciInf (fun y => hmin y.2)) ?_
      refine ciInf_le (f := fun y : stdSimplex ℝ (G.Act h) => F y.1) ⟨F x, ?_⟩ ⟨x, hx⟩
      rintro z ⟨y, rfl⟩
      exact hmin y.2
    choose μe h1 h2 using this
    exact ⟨μe, h1, h2⟩
  intro μe hμ hmin
  have hm_bounds : ∀ (i : Fin H) (s : G.St i.castSucc) (c : ℝ),
      (∀ s', 0 ≤ vdagger G ν μe i.succ s') → (∀ s', vdagger G ν μe i.succ s' ≤ c) →
      ∀ j : Fin K, 0 ≤ normStage G i (μe i s) (ν j i s) (vdagger G ν μe i.succ) s ∧
        normStage G i (μe i s) (ν j i s) (vdagger G ν μe i.succ) s ≤ 1 / H + c := by
    intro i s c h0 h1 j
    unfold normStage
    have hb : ∀ a b, 0 ≤ G.loss i s a b / (H : ℝ) + PV G i (vdagger G ν μe i.succ) s a b ∧
        G.loss i s a b / (H : ℝ) + PV G i (vdagger G ν μe i.succ) s a b ≤ 0 + (1 / H + c) := by
      intro a b
      have hp := PV_bounds (G := G) h0 h1 s a b
      have hl0 : 0 ≤ G.loss i s a b / (H : ℝ) := div_nonneg (G.loss_nonneg _ _ _ _) hHr.le
      have hl1 : G.loss i s a b / (H : ℝ) ≤ 1 / H :=
        div_le_div_of_nonneg_right (G.loss_le_one _ _ _ _) hHr.le
      exact ⟨add_nonneg hl0 hp.1, by linarith [hp.2]⟩
    refine ⟨Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      mul_nonneg (mul_nonneg ((hμ i s).1 a) ((hν j i s).1 b)) (hb a b).1)), ?_⟩
    have := avg_le (hμ i s) (hν j i s) (g := fun _ _ => (0:ℝ)) (fun a b => (hb a b).2)
    simpa using this
  have hgrid : ∀ (h : Fin (H + 1)) (s : G.St h), ∃ n : ℕ, n ≤ gridBound H K h ∧
      vdagger G ν μe h s = (n : ℝ) / ((H : ℝ) * K) ∧ 0 ≤ vdagger G ν μe h s ∧
      vdagger G ν μe h s ≤ ((H:ℝ) - h.val) / H := by
    intro h
    induction h using Fin.reverseInduction with
    | last =>
      intro s
      refine ⟨0, Nat.zero_le _, by rw [vd_last]; simp, by rw [vd_last], ?_⟩
      rw [vd_last, Fin.val_last, sub_self, zero_div]
    | cast i ih =>
      intro s
      have hi : (i.val : ℝ) + 1 ≤ H := by exact_mod_cast i.isLt
      by_cases h0 : i.val = 0
      · have e : vdagger G ν μe i.castSucc s = 0 := by rw [vd_castSucc, if_pos h0]
        refine ⟨0, Nat.zero_le _, by rw [e]; simp, by rw [e], ?_⟩
        rw [e, Fin.val_castSucc]
        exact div_nonneg (by linarith) hHr.le
      have e : vdagger G ν μe i.castSucc s =
          (⌈(H : ℝ) * K * ⨆ j : Fin K, normStage G i (μe i s) (ν j i s)
            (vdagger G ν μe i.succ) s⌉ : ℝ) / ((H : ℝ) * K) := by
        rw [vd_castSucc, if_neg h0]
      set m := ⨆ j : Fin K, normStage G i (μe i s) (ν j i s) (vdagger G ν μe i.succ) s with hm
      have h1 : ∀ s' : G.St i.succ, 0 ≤ vdagger G ν μe i.succ s' := fun s' => by
        obtain ⟨_, _, _, h, _⟩ := ih s'; exact h
      have h2 : ∀ s' : G.St i.succ, vdagger G ν μe i.succ s' ≤ ((H:ℝ) - (i.val + 1)) / H :=
        fun s' => by
          obtain ⟨_, _, _, _, h⟩ := ih s'
          simpa using h
      have hb := hm_bounds i s _ h1 h2
      have hm0 : 0 ≤ m :=
        le_trans (hb ⟨0, hK⟩).1 (le_ciSup (Finite.bddAbove_range
          (fun j => normStage G i (μe i s) (ν j i s) (vdagger G ν μe i.succ) s)) ⟨0, hK⟩)
      have hm1 : m ≤ ((H:ℝ) - i.val) / H := by
        refine ciSup_le (fun j => le_trans (hb j).2 (le_of_eq ?_))
        field_simp
        ring
      have hik : i.val ≤ H := i.isLt.le
      have hc1 : ⌈(H : ℝ) * K * m⌉ ≤ ((K * (H - i.val) : ℕ) : ℤ) := by
        rw [Int.ceil_le]
        have := mul_le_mul_of_nonneg_left hm1 hHK.le
        refine le_trans this (le_of_eq ?_)
        push_cast [Nat.cast_sub hik]
        field_simp
      have hc0 : 0 ≤ ⌈(H : ℝ) * K * m⌉ := Int.ceil_nonneg (mul_nonneg hHK.le hm0)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hc0
      have hnb : n ≤ K * (H - i.val) := by
        rw [hn] at hc1
        exact_mod_cast hc1
      have e' : vdagger G ν μe i.castSucc s = (n : ℝ) / ((H : ℝ) * K) := by
        rw [e, hn]
        simp
      refine ⟨n, ?_, e', by rw [e']; positivity, ?_⟩
      · simpa [gridBound, h0] using hnb
      · rw [e', Fin.val_castSucc, div_le_div_iff₀ hHK hHr]
        have : (n : ℝ) ≤ (K:ℝ) * ((H:ℝ) - i.val) := by
          have h3 : (n : ℝ) ≤ ((K * (H - i.val) : ℕ) : ℝ) := by exact_mod_cast hnb
          simpa [Nat.cast_sub hik] using h3
        have := mul_le_mul_of_nonneg_right this hHr.le
        linarith
  have hgap : ∀ (h : Fin (H + 1)) (s : G.St h), 0 < h.val →
        0 ≤ vdagger G ν μe h s - empValue G ν h s / (H : ℝ) ∧
        vdagger G ν μe h s - empValue G ν h s / (H : ℝ) ≤ ((H : ℝ) - h.val) / ((H : ℝ) * K) := by
    intro h
    induction h using Fin.reverseInduction with
    | last =>
      intro s _
      rw [vd_last, emp_last, Fin.val_last]
      simp
    | cast i ih =>
      intro s hi
      have hi0 : i.val ≠ 0 := by
        rw [Fin.val_castSucc] at hi
        omega
      have IH : ∀ s' : G.St i.succ, 0 ≤ vdagger G ν μe i.succ s' - empValue G ν i.succ s' / (H : ℝ) ∧
          vdagger G ν μe i.succ s' - empValue G ν i.succ s' / (H : ℝ) ≤
            ((H : ℝ) - (i.val + 1)) / ((H : ℝ) * K) := fun s' => by
        simpa using ih s' (by simp)
      set δ : ℝ := ((H : ℝ) - (i.val + 1)) / ((H : ℝ) * K) with hδ
      set m := ⨆ j : Fin K, normStage G i (μe i s) (ν j i s) (vdagger G ν μe i.succ) s with hm
      set S : Fin K → ℝ := fun j => stageVal G i (μe i s) (ν j i s) (empValue G ν i.succ) s with hS
      have eS : ∀ j, S j / H = ∑ a, ∑ b, μe i s a * ν j i s b *
          (G.loss i s a b / (H : ℝ) + PV G i (fun s' => empValue G ν i.succ s' / H) s a b) := by
        intro j
        simp only [hS, stageVal, Finset.sum_div]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        have : PV G i (fun s' => empValue G ν i.succ s' / H) s a b
            = PV G i (empValue G ν i.succ) s a b / H := by
          unfold PV
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun s' _ => by ring)
        rw [this]
        ring
      have hlow : ∀ j, S j / H ≤ normStage G i (μe i s) (ν j i s) (vdagger G ν μe i.succ) s := by
        intro j
        rw [eS]
        have := avg_le (hμ i s) (hν j i s) (c := 0)
          (f := fun a b => G.loss i s a b / (H : ℝ) +
            PV G i (fun s' => empValue G ν i.succ s' / H) s a b)
          (g := fun a b => G.loss i s a b / (H : ℝ) + PV G i (vdagger G ν μe i.succ) s a b)
          (fun a b => by
            have := PV_le (G := G) (c := 0) (f := fun s' => empValue G ν i.succ s' / H)
              (g := vdagger G ν μe i.succ) (fun s' => by linarith [(IH s').1]) s a b
            linarith)
        rw [add_zero] at this
        exact this
      have hup : ∀ j, normStage G i (μe i s) (ν j i s) (vdagger G ν μe i.succ) s ≤ S j / H + δ := by
        intro j
        rw [eS]
        exact avg_le (hμ i s) (hν j i s) (fun a b => by
          have := PV_le (G := G) (c := δ) (f := vdagger G ν μe i.succ)
            (g := fun s' => empValue G ν i.succ s' / H) (fun s' => by linarith [(IH s').2]) s a b
          linarith)
      have hbdd : BddAbove (Set.range S) := Finite.bddAbove_range _
      have hV : empValue G ν i.castSucc s = ⨆ j, S j := (hmin i s).symm
      have h1 : empValue G ν i.castSucc s / H ≤ m := by
        rw [hV, div_le_iff₀ hHr]
        refine ciSup_le (fun j => ?_)
        have := le_trans (hlow j) (le_ciSup (Finite.bddAbove_range
          (fun j => normStage G i (μe i s) (ν j i s) (vdagger G ν μe i.succ) s)) j)
        rw [div_le_iff₀ hHr] at this
        exact this
      have h2 : m ≤ empValue G ν i.castSucc s / H + δ := by
        refine ciSup_le (fun j => le_trans (hup j) ?_)
        rw [hV]
        have := div_le_div_of_nonneg_right (le_ciSup hbdd j) hHr.le
        linarith
      have e : vdagger G ν μe i.castSucc s = (⌈(H : ℝ) * K * m⌉ : ℝ) / ((H : ℝ) * K) := by
        rw [vd_castSucc, if_neg hi0]
      have h3 : m ≤ vdagger G ν μe i.castSucc s := by
        rw [e, le_div_iff₀ hHK, mul_comm]
        exact Int.le_ceil _
      have h4 : vdagger G ν μe i.castSucc s ≤ m + 1 / ((H : ℝ) * K) := by
        have : m + 1 / ((H : ℝ) * K) = ((H : ℝ) * K * m + 1) / ((H : ℝ) * K) := by
          field_simp
        rw [e, this]
        exact div_le_div_of_nonneg_right (Int.ceil_lt_add_one _).le hHK.le
      have h5 : δ + 1 / ((H : ℝ) * K) = ((H : ℝ) - i.val) / ((H : ℝ) * K) := by
        rw [hδ]
        ring
      rw [Fin.val_castSucc]
      exact ⟨by linarith, by linarith⟩
  have eY : ∀ (k : Fin K) (h : Fin H) (s : G.St h.castSucc),
      ∑ a, μe h s a * Ytab G (ν k) (vdagger G ν μe) h s a =
        normStage G h (μe h s) (ν k h s) (vdagger G ν μe h.succ) s := by
    intro k h s
    unfold Ytab normStage
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  refine ⟨?_, hgap, ?_, ?_⟩
  · choose n hn1 hn2 _ _ using hgrid
    refine ⟨fun h s => ⟨n h s, Nat.lt_succ_of_le (hn1 h s)⟩, ?_⟩
    funext h s
    exact (hn2 h s).symm
  · intro k h s h0
    rw [eY, vd_castSucc, if_neg (by omega : h.val ≠ 0), le_div_iff₀ hHK, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hHK.le) (Int.le_ceil _)
    exact le_ciSup (Finite.bddAbove_range
      (fun j => normStage G h (μe h s) (ν j h s) (vdagger G ν μe h.succ) s)) k
  · intro k h h0 s
    rw [eY]
    have hsucc : 0 < h.succ.val := by simp
    have hc : ∀ s' : G.St h.succ, vdagger G ν μe h.succ s' ≤
        empValue G ν h.succ s' / H + ((H : ℝ) - 1) / ((H : ℝ) * K) := by
      intro s'
      have := (hgap h.succ s' hsucc).2
      rw [Fin.val_succ, h0] at this
      have e : (H:ℝ) - ((0 + 1 : ℕ) : ℝ) = (H:ℝ) - 1 := by norm_num
      rw [e] at this
      linarith
    have h1 : normStage G h (μe h s) (ν k h s) (vdagger G ν μe h.succ) s ≤
        stageVal G h (μe h s) (ν k h s) (empValue G ν h.succ) s / H
          + ((H : ℝ) - 1) / ((H : ℝ) * K) := by
      have e : stageVal G h (μe h s) (ν k h s) (empValue G ν h.succ) s / H
          = ∑ a, ∑ b, μe h s a * ν k h s b *
            (G.loss h s a b / (H : ℝ) + PV G h (fun s' => empValue G ν h.succ s' / H) s a b) := by
        simp only [stageVal, Finset.sum_div]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        have : PV G h (fun s' => empValue G ν h.succ s' / H) s a b
            = PV G h (empValue G ν h.succ) s a b / H := by
          unfold PV
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun s' _ => by ring)
        rw [this]
        ring
      rw [e]
      exact avg_le (hμ h s) (hν k h s) (fun a b => by
        have := PV_le (G := G) (f := vdagger G ν μe h.succ)
          (g := fun s' => empValue G ν h.succ s' / H) hc s a b
        linarith)
    refine le_trans h1 (add_le_add_left (div_le_div_of_nonneg_right ?_ hHr.le) _)
    rw [← hmin h s]
    exact le_ciSup (Finite.bddAbove_range
      (fun j => stageVal G h (μe h s) (ν j h s) (empValue G ν h.succ) s)) k

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_vdagger_rounding := @UninformedMG.chk_vdagger_rounding
