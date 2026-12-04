-- Prove2me | solution 1 for periodicPositiveLowerWindowsAgainstInfiniteMonotoneTailDivergeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:10:37.108449+00:00
-- url     : https://prove2.me/submissions/d01cf477-cbef-4fdc-9a50-d0ba5e6bf128

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (T G : ℝ → ENNReal) (hT : Antitone T) (hTop : T 0 ≠ ⊤)
    (hInfinite : (∫⁻ s in Ici (0:ℝ), T s ∂volume) = ⊤)
    (a d b : ℝ) (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a) (hb : 0 < b)
    (hWindow : ∀ (n : ℕ) s, s ∈ Ioc ((n:ℝ)*a) ((n:ℝ)*a+d) → ENNReal.ofReal b ≤ G s) :
    (∫⁻ s in Ici (0:ℝ), T s * G s ∂volume) = ⊤ := by
  let f (n : ℕ) := ((n:ℝ)+1)*a
  let I (n : ℕ) := Ioc (f n) (f (n+1))
  let J (n : ℕ) := Ioc ((n:ℝ)*a) ((n:ℝ)*a+d)
  have hf : Monotone f := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hij) 1) ha.le
  have hNo : ¬BddAbove (Set.range f) := by
    rintro ⟨c,hc⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (c/a)
    have hh : c < (n:ℝ)*a := (div_lt_iff₀ ha).mp hn
    have hf' : (n:ℝ)*a ≤ f n := mul_le_mul_of_nonneg_right (by linarith) ha.le
    exact (hh.trans_le hf').not_ge (hc (Set.mem_range_self n))
  have hI : (⋃ n, I n) = Ioi a := by
    have he := iUnion_Ioc_map_succ_eq_Ioi (f := f) (fun n => hf (Nat.zero_le n)) hNo
    change (⋃ n : ℕ, Ioc (f n) (f (n+1))) = Ioi (f 0) at he
    simpa only [I, f, Nat.cast_zero,zero_add,one_mul] using he
  have hIdis : Pairwise (fun i j => Disjoint (I i) (I j)) :=
    hf.pairwise_disjoint_on_Ioc_succ
  have hT0 : (∫⁻ s in Icc (0:ℝ) a, T s ∂volume) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T 0 * ENNReal.ofReal a)
      (ENNReal.mul_ne_top hTop ENNReal.ofReal_ne_top) ?_
    calc
      _ ≤ ∫⁻ _ in Icc (0:ℝ) a, T 0 ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume)] with s hs
        exact hT hs.1
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  have hTail : (∫⁻ s in Ioi a, T s ∂volume) = ⊤ := by
    by_contra hN
    have hUnion : Icc (0:ℝ) a ∪ Ioi a = Ici 0 := by
      ext x
      simp only [mem_union,mem_Icc,mem_Ioi,mem_Ici]
      constructor
      · rintro (⟨hx,_⟩|hx)
        · exact hx
        · exact ha.le.trans hx.le
      · intro hx
        rcases le_or_gt x a with h|h
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr h
    rw [← hUnion,lintegral_union measurableSet_Ioi
      (Set.disjoint_left.mpr (fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂))] at hInfinite
    exact (ENNReal.add_ne_top.mpr ⟨hT0,hN⟩) hInfinite
  have hIs (n : ℕ) : (∫⁻ s in I n, T s ∂volume) ≤ ENNReal.ofReal a * T (f n) := by
    have hvol : volume (I n) = ENNReal.ofReal a := by
      rw [show I n = Ioc (f n) (f (n+1)) from rfl,Real.volume_Ioc]
      congr 1
      simp only [f,Nat.cast_add,Nat.cast_one]
      ring
    calc
      _ ≤ ∫⁻ _ in I n, T (f n) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet (I n) from measurableSet_Ioc) (μ := volume)] with s hs
        exact hT hs.1.le
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,hvol,mul_comm]
  have hSum : (∑' n, T (f n)) = ⊤ := by
    by_contra hn
    have he := ENNReal.tsum_le_tsum hIs
    rw [ENNReal.tsum_mul_left] at he
    rw [← hI,lintegral_iUnion (fun _ => measurableSet_Ioc) hIdis] at hTail
    exact (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) he) hTail
  have hJdis : Pairwise (fun i j => Disjoint (J i) (J j)) := by
    intro i j hne
    have hh (i j : ℕ) (h : i < j) : Disjoint (J i) (J j) := by
      apply Set.disjoint_left.mpr
      intro s hi hj
      have h₁ : s ≤ (i:ℝ)*a+d := hi.2
      have h₂ : (j:ℝ)*a < s := hj.1
      have h₃ : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      have h₄ := mul_le_mul_of_nonneg_right h₃ ha.le
      linarith
    exact (lt_or_gt_of_ne hne).elim (hh i j) (fun h => (hh j i h).symm)
  have hJs (n : ℕ) :
      ENNReal.ofReal b * ENNReal.ofReal d * T (f n) ≤ ∫⁻ s in J n, T s * G s ∂volume := by
    have hv : volume (J n) = ENNReal.ofReal d := by
      rw [show J n = Ioc ((n:ℝ)*a) ((n:ℝ)*a+d) from rfl,Real.volume_Ioc]
      simp
    calc
      _ = ∫⁻ _ in J n, T (f n) * ENNReal.ofReal b ∂volume := by
        rw [lintegral_const,Measure.restrict_apply_univ,hv]
        ac_rfl
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet (J n) from measurableSet_Ioc) (μ := volume)] with s hs
        have h : s ≤ f n := by
          have he : s ≤ (n:ℝ)*a+d := hs.2
          dsimp [f]
          linarith
        exact mul_le_mul' (hT h) (hWindow n s hs)
  have hBig (n : ℕ) : J n ⊆ Ici (0:ℝ) := by
    intro x hx
    have h : (n:ℝ)*a < x := hx.1
    exact (mul_nonneg (Nat.cast_nonneg n) ha.le).trans h.le
  apply top_unique
  calc
    ⊤ = ∑' n, ENNReal.ofReal b * ENNReal.ofReal d * T (f n) := by
      rw [ENNReal.tsum_mul_left,hSum,ENNReal.mul_top]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr hb).ne' (ENNReal.ofReal_pos.mpr hd).ne'
    _ ≤ ∑' n, ∫⁻ s in J n, T s * G s ∂volume := ENNReal.tsum_le_tsum hJs
    _ = ∫⁻ s in ⋃ n, J n, T s * G s ∂volume :=
      (lintegral_iUnion (fun _ => measurableSet_Ioc) hJdis _).symm
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono (iUnion_subset hBig) le_rfl) le_rfl
