-- Prove2me | solution 1 for positiveBivariateJumpWeightEqualsPointFamilyIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:29:21.12081+00:00
-- url     : https://prove2.me/submissions/f6b71760-068e-46e3-ac68-f831102d30bd

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal
set_option autoImplicit false
open Classical

/-- Reindex a weighted time-jump count by the active atoms of a simple
point family. Every eligible jump time has exactly one contributing
point; inactive enumerator entries are discarded. -/
private theorem weightedJumpCountEqualsSimplePointFamilySumV1
    {I T : Type} (t : I → T) (A : Set I) (B : Set T) (f : T → ENNReal)
    (hTA : ∀ i ∈ A, t i ∈ B) (hInj : Set.InjOn t A)
    (hCover : ∀ u ∈ B, ∃ i ∈ A, t i = u) :
    (∑' u : T, B.indicator f u) = ∑' i : I, A.indicator (f ∘ t) i := by
  classical
  let r (i : A) : B := ⟨t i.1,hTA i.1 i.2⟩
  have hI : Function.Injective r := by
    intro i j hij
    apply Subtype.ext
    exact hInj i.2 j.2 (congrArg Subtype.val hij)
  have hS : Function.Surjective r := by
    intro u
    obtain ⟨i,hi,he⟩ := hCover u.1 u.2
    exact ⟨⟨i,hi⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective r ⟨hI,hS⟩
  calc
    _ = ∑' u : B, f u.1 := (tsum_subtype B f).symm
    _ = ∑' i : A, f (t i.1) := (e.tsum_eq (fun u : B => f u.1)).symm
    _ = _ := tsum_subtype A (f ∘ t)

/-- Identify the survival-reward sum on positive bivariate jumps with the
same weighted mark count in a simple Poisson point representation. -/
theorem solution
    {Ω : Type}
    (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → ℝ × (ℝ × ℝ)) (w : Ω)
    (X Y : NNReal → ℝ)
    (At Ah : Set ℝ) (hAt : MeasurableSet At) (hAh : MeasurableSet Ah)
    (hPos : ∀ z ∈ Ah, 0 < z)
    (h : NNReal) (f : ℝ → ENNReal) (hf : Measurable f)
    (hInj : ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (hMark : ∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
      let s := (Z i.1 i.2 w).1.toNNReal
      (X s-Function.leftLim X s,Y s-Function.leftLim Y s) = (Z i.1 i.2 w).2)
    (hCover : ∀ s : NNReal, 0 < s → 0 < Y s-Function.leftLim Y s →
      ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (s:ℝ)) :
    (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧
      X s-Function.leftLim X s ∈ At ∧ Y s-Function.leftLim Y s ∈ Ah
      then f s else 0) =
      ∫⁻ z : ℝ × (ℝ × ℝ) in Ioc (0:ℝ) (h:ℝ) ×ˢ (At ×ˢ Ah),
        f z.1 ∂(poissonRandomMeasure K Z w) := by
  classical
  let t (i : ℕ × ℕ) := (Z i.1 i.2 w).1.toNNReal
  let M : Set (ℝ × (ℝ × ℝ)) := Ioc (0:ℝ) (h:ℝ) ×ˢ (At ×ˢ Ah)
  let A : Set (ℕ × ℕ) := {i | i.2 < K i.1 w ∧ Z i.1 i.2 w ∈ M}
  let B : Set NNReal := {s | 0 < s ∧ s ≤ h ∧
      X s-Function.leftLim X s ∈ At ∧ Y s-Function.leftLim Y s ∈ Ah}
  have hM : MeasurableSet M := measurableSet_Ioc.prod (hAt.prod hAh)
  have hCast (i : ℕ × ℕ) (hi : i ∈ A) : (t i : ℝ) = (Z i.1 i.2 w).1 := by
    exact Real.coe_toNNReal _ hi.2.1.1.le
  have hAB (i : ℕ × ℕ) (hi : i ∈ A) : t i ∈ B := by
    have hiM : Z i.1 i.2 w ∈ M := hi.2
    have hj := hMark i hi.1 hiM.1.1
    change (X (t i)-Function.leftLim X (t i),
      Y (t i)-Function.leftLim Y (t i)) = (Z i.1 i.2 w).2 at hj
    have hA₁ : X (t i)-Function.leftLim X (t i) ∈ At := by
      have he : X (t i)-Function.leftLim X (t i) = (Z i.1 i.2 w).2.1 := congrArg Prod.fst hj
      rw [he]
      exact hiM.2.1
    have hA₂ : Y (t i)-Function.leftLim Y (t i) ∈ Ah := by
      have he : Y (t i)-Function.leftLim Y (t i) = (Z i.1 i.2 w).2.2 := congrArg Prod.snd hj
      rw [he]
      exact hiM.2.2
    have ha : (0:ℝ) < (t i:ℝ) := by rw [hCast i hi]; exact hiM.1.1
    have hb : (t i:ℝ) ≤ (h:ℝ) := by rw [hCast i hi]; exact hiM.1.2
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb,hA₁,hA₂⟩
  have hI : Set.InjOn t A := by
    intro i hi j hj hij
    apply hInj i j hi.1 hj.1
    rw [← hCast i hi,← hCast j hj,hij]
  have hC (s : NNReal) (hs : s ∈ B) : ∃ i ∈ A, t i = s := by
    obtain ⟨i,hi,hiT⟩ := hCover s hs.1 (hPos _ hs.2.2.2)
    have hsReal : 0 < (s:ℝ) := by exact_mod_cast hs.1
    have hI₀ : 0 < (Z i.1 i.2 w).1 := by rw [hiT]; exact hsReal
    have hSel : t i = s := by simp [t,hiT]
    have hm := hMark i hi hI₀
    change (X (t i)-Function.leftLim X (t i),
      Y (t i)-Function.leftLim Y (t i)) = (Z i.1 i.2 w).2 at hm
    rw [hSel] at hm
    refine ⟨i,⟨hi,?_⟩,hSel⟩
    exact ⟨⟨hI₀,by rw [hiT]; exact_mod_cast hs.2.1⟩,
      by rw [← hm]; exact ⟨hs.2.2.1,hs.2.2.2⟩⟩
  have hRe := weightedJumpCountEqualsSimplePointFamilySumV1 t A B (fun s => f s) hAB hI hC
  have hLeft :
      (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧
        X s-Function.leftLim X s ∈ At ∧ Y s-Function.leftLim Y s ∈ Ah then f s else 0) =
      ∑' s : NNReal, B.indicator (fun s => f s) s := by
    apply tsum_congr
    intro s
    by_cases hs : s ∈ B
    · have hh : 0 < s ∧ s ≤ h ∧
        X s-Function.leftLim X s ∈ At ∧ Y s-Function.leftLim Y s ∈ Ah := hs
      rw [if_pos hh,indicator_of_mem hs]
    · have hh : ¬ (0 < s ∧ s ≤ h ∧
        X s-Function.leftLim X s ∈ At ∧ Y s-Function.leftLim Y s ∈ Ah) := hs
      rw [if_neg hh,indicator_of_notMem hs]
  change _ = ∫⁻ z : ℝ × (ℝ × ℝ) in M, f z.1 ∂(poissonRandomMeasure K Z w)
  have hMg : Measurable (M.indicator (fun z : ℝ × (ℝ × ℝ) => f z.1)) :=
    (hf.comp measurable_fst).indicator hM
  have hCounting := pointFamilyPairLIntegralV1 K Z w (M.indicator (fun z => f z.1)) hMg
  rw [hLeft,hRe,← lintegral_indicator hM,hCounting]
  apply tsum_congr
  intro i
  have hF : f (t i) = f (Z i.1 i.2 w).1 ∨ i ∉ A := by
    by_cases hi : i ∈ A
    · exact Or.inl (congrArg f (hCast i hi))
    · exact Or.inr hi
  by_cases hi : i.2 < K i.1 w
  · rw [if_pos hi]
    by_cases hiM : Z i.1 i.2 w ∈ M
    · have hp : i ∈ A := ⟨hi,hiM⟩
      rw [indicator_of_mem hp,indicator_of_mem hiM]
      exact congrArg f (hCast i hp)
    · exact (indicator_of_notMem (show i ∉ A from fun h => hiM h.2) _).trans
        (indicator_of_notMem hiM _).symm
  · rw [if_neg hi]
    exact indicator_of_notMem (show i ∉ A from fun h => hi h.1) _
