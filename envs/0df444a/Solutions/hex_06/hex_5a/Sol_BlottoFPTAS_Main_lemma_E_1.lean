-- Prove2me | solution 1 for BlottoFPTAS.Main.lemma_E_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:53:25.489527+00:00
-- url     : https://prove2.me/submissions/f8596b02-c34a-4fe4-871f-0828dfb4bf29

import Mathlib
import Definitions.hex_b4.hex_06.Def_BlottoFPTAS_Main_Anchors

open MeasureTheory BlottoFPTAS.Main

namespace E1

lemma integral_uniform {m R : ℕ} (hR : 0 < R) (f : Fin R → Fin m → ℝ) (g : (Fin m → ℝ) → ℝ) :
    ∫ x, g x ∂(uniformList (List.ofFn f)) = (∑ i, g (f i)) / R := by
  unfold uniformList
  rw [List.map_ofFn, List.sum_ofFn, integral_smul_measure, integral_finset_sum_measure]
  · simp only [Function.comp_apply, integral_dirac, List.length_ofFn, smul_eq_mul]
    rw [ENNReal.toReal_inv]; simp [div_eq_inv_mul]
  · intro i _
    exact integrable_dirac (by simp)

lemma share_le_one (s t : ℝ) : share s t ≤ 1 := by unfold share; split_ifs <;> norm_num
lemma share_nonneg (s t : ℝ) : 0 ≤ share s t := by unfold share; split_ifs <;> norm_num
lemma share_of_lt {s t : ℝ} (h : s < t) : share s t = 0 := by
  unfold share; rw [if_neg (not_lt.mpr h.le), if_neg h.ne]
lemma share_of_gt {s t : ℝ} (h : t < s) : share s t = 1 := by unfold share; rw [if_pos h]

lemma fiber_sum {m R K : ℕ} (hK : 0 < K) (lab : Fin R → Fin m → Fin K)
    (hlab : ∀ j l, K * (Finset.univ.filter fun i => lab i j = l).card = R) (g : Fin K → ℝ) (j : Fin m) :
    ∑ i, g (lab i j) = ((R : ℝ) / K) * ∑ l, g l := by
  rw [← Finset.sum_fiberwise Finset.univ (fun i => lab i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g l) (fun i hi => by simp at hi; rw [hi])]
  rw [Finset.sum_const, nsmul_eq_mul]
  have h := hlab j l
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have h' : (R : ℝ) = K * ((Finset.univ.filter fun i => lab i j = l).card : ℝ) := by
    exact_mod_cast h.symm
  rw [h']; field_simp

lemma pay_tab {m R : ℕ} (a : ℕ) (hR : 0 < R) (w : Fin m → ℝ) (lab : Fin R → Fin m → Fin (Klab a))
    (hlab : EachLabelOneOverK a lab) (v : Fin m → Fin (Klab a) → ℝ) (z : Fin m → ℝ) :
    ∫ x, payoff w z x ∂(tableLaw a v lab) =
      ∑ j, w j * (∑ l, share (z j) (v j l)) / Klab a := by
  unfold tableLaw
  rw [integral_uniform hR]
  simp only [payoff, rowAlloc]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, fiber_sum (by unfold Klab; positivity) lab hlab (fun l => share (z j) (v j l)) j]
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hK' : (Klab a : ℝ) ≠ 0 := by unfold Klab; positivity
  field_simp

lemma card_le {K : ℕ} (b : Fin K) : ((Finset.univ.filter fun l : Fin K => l ≤ b).card : ℝ) = b + 1 := by
  have : (Finset.univ.filter fun l : Fin K => l ≤ b) = Finset.Iic b := by ext; simp
  rw [this, Fin.card_Iic]; push_cast; ring

end E1

open E1

theorem solution {m R : ℕ} (hm : 2 ≤ m) (a : ℕ) (ha : 1 ≤ a) (w : Fin m → ℝ)
    (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1) (hR : 0 < R)
    (lab : Fin R → Fin m → Fin (Klab a)) (hlab : EachLabelOneOverK a lab)
    (u : Fin m → Fin (Klab a) → ℝ) (hu : IsStatic a u lab) (β₀ β : ℝ) (hβ₀ : 0 < β₀)
    (hβ : β₀ < β) (u' : Fin m → Fin (Klab a) → ℝ)
    (hu' : (∃ γ : ℝ, β < γ ∧ InP a w u β₀ lab γ u') ∨
      ((∀ l : Fin m → Fin (Klab a), tupleScore a w l ≤ hStar a w u β₀) ∧ u' = 0)) :
    (∀ i, ∑ j, u' j (lab i j) ≤ 1) ∧
      U w (tableLaw a u' lab) β ≤ U w (tableLaw a u lab) β₀ + m / Sscore m a := by
  -- unify the two cases
  have hS' : IsStatic a u' lab := by
    rcases hu' with ⟨γ, _, hP⟩ | ⟨_, rfl⟩
    · exact hP.1
    · refine ⟨fun _ => rfl, fun _ _ _ _ => le_rfl, fun _ _ => by simp, fun _ => by simp⟩
  have hsc : ∀ l, anchorSum a u' l ≤ β → tupleScore a w l ≤ hStar a w u β₀ := by
    intro l hl
    rcases hu' with ⟨γ, hγ, hP⟩ | ⟨h, _⟩
    · by_contra hc
      have := hP.2 l (lt_of_not_ge hc)
      linarith
    · exact h l
  refine ⟨hS'.2.2.2, ?_⟩
  have hKpos : (0 : ℝ) < (Klab a) := by unfold Klab; positivity
  have hSpos : (0 : ℝ) < (Sscore m a) := by unfold Sscore pow2ceil; positivity
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- h* is attained
  set Hset := {h : ℤ | ∃ l : Fin m → Fin (Klab a), anchorSum a u l < β₀ ∧ h = tupleScore a w l}
  have hfin : Hset.Finite :=
    (Set.finite_range (tupleScore a w)).subset (by rintro h ⟨l, _, rfl⟩; exact ⟨l, rfl⟩)
  have hne : Hset.Nonempty := ⟨tupleScore a w 0, 0, by simp [anchorSum, hu.1, hβ₀], rfl⟩
  obtain ⟨l', hl'a, hl'h⟩ := Int.csSup_mem hne hfin.bddAbove
  have hh : hStar a w u β₀ = tupleScore a w l' := hl'h
  -- the payoff of any z against any table is at most 1
  have hbdd : ∀ (v : Fin m → Fin (Klab a) → ℝ) (c : ℝ),
      BddAbove (Set.range fun z : X m c => ∫ x, payoff w z.1 x ∂(tableLaw a v lab)) := by
    intro v c
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only
    rw [pay_tab a hR w lab hlab]
    calc ∑ j, w j * (∑ l, share (z.1 j) (v j l)) / (Klab a) ≤ ∑ j, w j * ((Klab a) : ℝ) / (Klab a) := by
          refine Finset.sum_le_sum fun j _ => ?_
          gcongr
          · exact (hw j).le
          · calc ∑ l, share (z.1 j) (v j l) ≤ ∑ _l : Fin (Klab a), (1 : ℝ) :=
                  Finset.sum_le_sum fun l _ => share_le_one _ _
              _ = (Klab a) := by simp
      _ = 1 := by simp only [mul_div_assoc, div_self hKpos.ne', mul_one, hsum]
  -- lower bound on U(u; β₀)
  have hlow : ∑ j, w j * ((l' j : ℝ) + 1) / (Klab a) ≤ U w (tableLaw a u lab) β₀ := by
    set δ := (β₀ - anchorSum a u l') / m
    have hδ : 0 < δ := div_pos (by linarith) hmpos
    let z' : Fin m → ℝ := fun j => u j (l' j) + δ
    have hz' : z' ∈ X m β₀ := by
      refine ⟨fun j => ?_, ?_⟩
      · have := hu.2.1 j 0 (l' j) (Fin.zero_le _)
        rw [hu.1 j] at this
        simp only [z']; linarith
      · simp only [z', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have : (m : ℝ) * δ = β₀ - anchorSum a u l' := by
          simp only [δ]; field_simp
        unfold anchorSum at this; linarith
    refine le_trans ?_ (le_ciSup (hbdd u β₀) ⟨z', hz'⟩)
    simp only
    rw [pay_tab a hR w lab hlab]
    refine Finset.sum_le_sum fun j _ => ?_
    gcongr
    · exact (hw j).le
    · rw [← card_le]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun l _ => ?_
      split_ifs with hl
      · rw [share_of_gt]
        · simp
        · have := hu.2.1 j l (l' j) hl
          simp only [z']; linarith
      · simpa using share_nonneg _ _
  -- upper bound for every z
  have hnonemp : Nonempty (X m β) := ⟨⟨0, fun _ => le_rfl, by simp; linarith⟩⟩
  refine ciSup_le fun z => ?_
  rw [pay_tab a hR w lab hlab]
  have hz0 := z.2.1
  have hzs := z.2.2
  have hfne : ∀ j, (Finset.univ.filter fun l : Fin (Klab a) => u' j l ≤ z.1 j).Nonempty :=
    fun j => ⟨0, by simp [hS'.1 j, hz0 j]⟩
  let lz : Fin m → Fin (Klab a) := fun j => (Finset.univ.filter fun l : Fin (Klab a) => u' j l ≤ z.1 j).max' (hfne j)
  have hlz1 : ∀ j, u' j (lz j) ≤ z.1 j := fun j => by
    have := Finset.max'_mem _ (hfne j)
    simpa using this
  have hlz2 : ∀ j l, u' j l ≤ z.1 j → l ≤ lz j := fun j l hl =>
    Finset.le_max' _ l (by simpa using hl)
  have hup : ∀ j, ∑ l, share (z.1 j) (u' j l) ≤ (lz j : ℝ) + 1 := by
    intro j
    rw [← card_le, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs with hl
    · simpa using share_le_one _ _
    · rw [share_of_lt]
      by_contra hc
      exact hl (hlz2 j l (le_of_not_gt hc))
  have hanch : anchorSum a u' lz ≤ β := by
    unfold anchorSum
    exact (Finset.sum_le_sum fun j _ => hlz1 j).trans hzs
  have hsz := hsc lz hanch
  rw [hh] at hsz
  have hsz' : ((tupleScore a w lz : ℤ) : ℝ) ≤ ((tupleScore a w l' : ℤ) : ℝ) := by exact_mod_cast hsz
  have hA : ((Sscore m a) : ℝ) * (∑ j, w j * ((lz j : ℝ) + 1) / (Klab a)) - m < (tupleScore a w lz : ℝ) := by
    unfold tupleScore score
    push_cast
    rw [Finset.mul_sum]
    have : ∑ j, (((Sscore m a) : ℝ) * (w j * ((lz j : ℝ) + 1) / (Klab a)) - 1) <
        ∑ j, (⌊(Sscore m a : ℝ) * w j * ((lz j : ℝ) + 1) / Klab a⌋ : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      intro j _
      have := Int.sub_one_lt_floor ((Sscore m a : ℝ) * w j * ((lz j : ℝ) + 1) / Klab a)
      have e : ((Sscore m a) : ℝ) * (w j * ((lz j : ℝ) + 1) / (Klab a)) = ((Sscore m a) : ℝ) * w j * ((lz j : ℝ) + 1) / (Klab a) := by ring
      rw [e]; exact this
    rw [Finset.sum_sub_distrib] at this
    simpa using this
  have hB : (tupleScore a w l' : ℝ) ≤ ((Sscore m a) : ℝ) * (∑ j, w j * ((l' j : ℝ) + 1) / (Klab a)) := by
    unfold tupleScore score
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := Int.floor_le ((Sscore m a : ℝ) * w j * ((l' j : ℝ) + 1) / Klab a)
    calc _ ≤ _ := this
      _ = _ := by ring
  have hAB : ∑ j, w j * ((lz j : ℝ) + 1) / (Klab a) ≤ ∑ j, w j * ((l' j : ℝ) + 1) / (Klab a) + m / (Sscore m a) := by
    have h1 : ((Sscore m a) : ℝ) * (∑ j, w j * ((lz j : ℝ) + 1) / (Klab a)) ≤
        ((Sscore m a) : ℝ) * (∑ j, w j * ((l' j : ℝ) + 1) / (Klab a) + m / (Sscore m a)) := by
      rw [mul_add, mul_div_cancel₀ _ hSpos.ne']; linarith
    exact le_of_mul_le_mul_left h1 hSpos
  calc ∑ j, w j * (∑ l, share (z.1 j) (u' j l)) / (Klab a) ≤ ∑ j, w j * ((lz j : ℝ) + 1) / (Klab a) := by
        refine Finset.sum_le_sum fun j _ => ?_
        gcongr
        · exact (hw j).le
        · exact hup j
    _ ≤ _ := hAB
    _ ≤ _ := by linarith
