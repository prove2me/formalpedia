-- Prove2me | solution 1 for stoppedBivariateSelectedCrossingAdmitsRawMeasurableEventV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:52:22.842239+00:00
-- url     : https://prove2.me/submissions/c22a18ec-afb2-4882-8ea1-d4b79f96013e

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_3d.hex_0e.Thm_measurableRealPairStrictCrossingCertificateV1
open Set Filter MeasureTheory
open scoped ENNReal NNReal
open Set Filter
open scoped NNReal Topology
open scoped NNReal Topology ENNReal
set_option autoImplicit false

private theorem measurableStoppedBivariatePrefixTestFamilyV1
    (d : ℕ → NNReal)
    (C : Set (NNReal → ℝ × ℝ)) (hC : MeasurableSet C)
    (u : (NNReal → ℝ × ℝ) → ENNReal) (hu : Measurable u) :
    let R := WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal)
    let W (k : ℕ) (z : R) (t : NNReal) : ℝ × ℝ :=
      ((↑((z.2 (min t (d k))).1.untopD 0 : NNReal):ℝ),
       (↑((z.2 (min t (d k))).2.untopD 0 : NNReal):ℝ))
    MeasurableSet {z : R | ∃ k : ℕ, (d k:WithTop NNReal) < z.1 ∧
      W k z ∈ C ∧ u (W k z) ≠ ⊤} := by
  dsimp only
  let R := WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal)
  let W (k : ℕ) (z : R) (t : NNReal) : ℝ × ℝ :=
    ((↑((z.2 (min t (d k))).1.untopD 0 : NNReal):ℝ),
     (↑((z.2 (min t (d k))).2.untopD 0 : NNReal):ℝ))
  have hF : Measurable (fun z : WithTop NNReal => ((z.untopD 0:NNReal):ℝ)) :=
    NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0)
  have hW (k : ℕ) : Measurable (W k) := by
    apply measurable_pi_lambda
    intro t
    have hm := (measurable_pi_apply (min t (d k))).comp
      (measurable_snd : Measurable (Prod.snd : R → _))
    exact (hF.comp hm.fst).prodMk (hF.comp hm.snd)
  have hM (k : ℕ) : MeasurableSet {z : R | (d k:WithTop NNReal) < z.1 ∧
      W k z ∈ C ∧ u (W k z) ≠ ⊤} :=
    measurable_fst measurableSet_Ioi |>.inter
      ((hC.preimage (hW k)).inter
        ((measurableSet_singleton (⊤:ENNReal)).compl.preimage (hu.comp (hW k))))
  have he : {z : R | ∃ k : ℕ, (d k:WithTop NNReal) < z.1 ∧
      W k z ∈ C ∧ u (W k z) ≠ ⊤} =
      ⋃ k : ℕ, {z : R | (d k:WithTop NNReal) < z.1 ∧ W k z ∈ C ∧ u (W k z) ≠ ⊤} := by
    ext z
    simp
  rw [he]
  exact MeasurableSet.iUnion hM


private theorem denseAlivePrefixesDetectExactlyAliveMarkedCrossingV1
    (f g fl gl : NNReal → ℝ) (D : WithTop NNReal)
    (b : ℕ → NNReal)
    (hd : ∀ s : NNReal, (s:WithTop NNReal) < D →
      ∃ k : ℕ, s < b k ∧ (b k:WithTop NNReal) < D)
    (x : ℝ) (T S B A : Set ℝ)
    (hClip : ∀ k : ℕ, (b k:WithTop NNReal) < D → ∀ s : NNReal, 0 < s → s ≤ b k →
      Function.leftLim (fun u => f (min u (b k))) s = fl s ∧
      Function.leftLim (fun u => g (min u (b k))) s = gl s) :
    (∃ k : ℕ, (b k:WithTop NNReal) < D ∧
      ∃ s : NNReal, 0 < s ∧
        (∀ r < s, g (min r (b k)) ≤ x) ∧ x < g (min s (b k)) ∧
        Function.leftLim (fun u => g (min u (b k))) s ∈ Icc (0:ℝ) x ∧
        g (min s (b k))-x ∈ A ∧
        x-Function.leftLim (fun u => g (min u (b k))) s ∈ B ∧
        f (min s (b k))-Function.leftLim (fun u => f (min u (b k))) s ∈ T ∧
        Function.leftLim (fun u => f (min u (b k))) s ∈ S) ↔
    (∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < D ∧
      (∀ r < s, g r ≤ x) ∧ x < g s ∧ gl s ∈ Icc (0:ℝ) x ∧
      g s-x ∈ A ∧ x-gl s ∈ B ∧ f s-fl s ∈ T ∧ fl s ∈ S) := by
  constructor
  · rintro ⟨k,hD,s,hs,hPre,hx,hgL,hA,hB,hT,hS⟩
    have hsb : s ≤ b k := by
      by_contra! h
      have h₁ := hPre (b k) h
      rw [min_self] at h₁
      rw [min_eq_right h.le] at hx
      exact hx.not_ge h₁
    obtain ⟨hf,hg⟩ := hClip k hD s hs hsb
    have he : ∀ r < s, g r ≤ x := fun r hr => by
      simpa only [min_eq_left (hr.le.trans hsb)] using hPre r hr
    refine ⟨s,hs,(WithTop.coe_le_coe.mpr hsb).trans_lt hD,he,?_,?_,?_,?_,?_,?_⟩
    · simpa only [min_eq_left hsb] using hx
    · simpa only [hg] using hgL
    · simpa only [min_eq_left hsb] using hA
    · simpa only [hg] using hB
    · simpa only [min_eq_left hsb,hf] using hT
    · simpa only [hf] using hS
  · rintro ⟨s,hs,hD,hP,hx,hgL,hA,hB,hT,hS⟩
    obtain ⟨k,hk,hkD⟩ := hd s hD
    obtain ⟨hf,hg⟩ := hClip k hkD s hs hk.le
    have he : ∀ r < s, g (min r (b k)) ≤ x := fun r hr => by
      simpa only [min_eq_left (hr.le.trans hk.le)] using hP r hr
    refine ⟨k,hkD,s,hs,he,?_,?_,?_,?_,?_,?_⟩
    · simpa only [min_eq_left hk.le] using hx
    · simpa only [hg] using hgL
    · simpa only [min_eq_left hk.le] using hA
    · simpa only [hg] using hB
    · simpa only [min_eq_left hk.le,hf] using hT
    · simpa only [hf] using hS


theorem solution
    (x : ℝ) (hx : 0 < x) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    let Raw := WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal)
    ∃ C : Set Raw, MeasurableSet C ∧
      ∀ (f g : NNReal → NNReal) (fl gl : NNReal → ℝ) (D : WithTop NNReal),
      let castF (s : NNReal) : ℝ := f s
      let castG (s : NNReal) : ℝ := g s
      let clipF (b s : NNReal) := castF (min s b)
      let clipG (b s : NNReal) := castG (min s b)
      let stopped (s : NNReal) : WithTop NNReal × WithTop NNReal :=
        if (s:WithTop NNReal) < D then (f s,g s) else (⊤,⊤)
      (∀ b : NNReal, (b:WithTop NNReal) < D →
        Monotone (clipF b) ∧ Monotone (clipG b) ∧ clipG b 0 = 0 ∧
        (∀ t, ContinuousWithinAt (clipF b) (Ici t) t) ∧
        (∀ t, ContinuousWithinAt (clipG b) (Ici t) t) ∧
        (∀ s : NNReal, 0 < s → s ≤ b →
          Function.leftLim (clipF b) s = fl s ∧ Function.leftLim (clipG b) s = gl s)) →
      ((D,stopped) ∈ C ↔ ∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < D ∧
        (∀ r < s, castG r ≤ x) ∧ x < castG s ∧ gl s ∈ Icc 0 x ∧
        castG s-x ∈ A ∧ x-gl s ∈ B ∧ castF s-fl s ∈ T ∧ fl s ∈ S) := by
  classical
  dsimp only
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_dense_seq NNReal
  obtain ⟨C₀,hC₀,hCert⟩ := measurableRealPairStrictCrossingCertificateV1 x hx T S B A hT hS hB hA
  let Raw := WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal)
  let W (k : ℕ) (z : Raw) (t : NNReal) : ℝ × ℝ :=
    ((↑((z.2 (min t (b k))).1.untopD 0 : NNReal):ℝ),
     (↑((z.2 (min t (b k))).2.untopD 0 : NNReal):ℝ))
  let C : Set Raw := {z | ∃ k : ℕ, (b k:WithTop NNReal) < z.1 ∧ W k z ∈ C₀}
  have hC : MeasurableSet C := by
    have h := measurableStoppedBivariatePrefixTestFamilyV1 b C₀ hC₀
      (fun _ => (0:ENNReal)) measurable_const
    simpa [C,W] using h
  refine ⟨C,hC,?_⟩
  intro f g fl gl D
  intro hClip
  let castF (s : NNReal) : ℝ := f s
  let castG (s : NNReal) : ℝ := g s
  let stopped (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D then (f s,g s) else (⊤,⊤)
  have hW (k : ℕ) (hk : (b k:WithTop NNReal) < D) :
      W k (D,stopped) = fun t => (castF (min t (b k)),castG (min t (b k))) := by
    funext t
    have hm : ((min t (b k):NNReal):WithTop NNReal) < D :=
      (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans_lt hk
    have hs : stopped (min t (b k)) =
        ((f (min t (b k)) : WithTop NNReal),(g (min t (b k)) : WithTop NNReal)) :=
      if_pos hm
    change ((↑((stopped (min t (b k))).1.untopD 0 : NNReal):ℝ),
      (↑((stopped (min t (b k))).2.untopD 0 : NNReal):ℝ)) = _
    rw [hs] <;> rfl
  have hDense (s : NNReal) (hs : (s:WithTop NNReal) < D) :
      ∃ k : ℕ, s < b k ∧ (b k:WithTop NNReal) < D := by
    obtain ⟨d,hsd,hdD⟩ := exists_between hs
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hdD.trans_le le_top))
    rw [← hu,WithTop.coe_lt_coe] at hsd
    obtain ⟨v,hsv,hvu⟩ := exists_between hsd
    obtain ⟨k,hk⟩ := hb.exists_mem_open isOpen_Ioo ⟨v,hsv,hvu⟩
    have huD : (u:WithTop NNReal) < D := by rwa [hu]
    exact ⟨k,hk.1,(WithTop.coe_lt_coe.mpr hk.2).trans huD⟩
  have hEnds (k : ℕ) (hk : (b k:WithTop NNReal) < D) (s : NNReal) (hs : 0 < s) (hsb : s ≤ b k) :
      Function.leftLim (fun u => castF (min u (b k))) s = fl s ∧
        Function.leftLim (fun u => castG (min u (b k))) s = gl s :=
    (hClip (b k) hk).2.2.2.2.2 s hs hsb
  refine Iff.trans ?_ (denseAlivePrefixesDetectExactlyAliveMarkedCrossingV1
    castF castG fl gl D b hDense x T S B A hEnds)
  constructor <;> rintro ⟨k,hk,hk'⟩ <;> refine ⟨k,hk,?_⟩
  · obtain ⟨hmf,hmg,hz,hrf,hrg,_⟩ := hClip (b k) hk
    rw [hW k hk] at hk'
    exact (hCert _ _ hmf hmg hz hrf hrg).mp hk'
  · obtain ⟨hmf,hmg,hz,hrf,hrg,_⟩ := hClip (b k) hk
    rw [hW k hk]
    exact (hCert _ _ hmf hmg hz hrf hrg).mpr hk'
