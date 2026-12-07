-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.conservative_of_finite_right_slope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T09:10:18.534194+00:00
-- url     : https://prove2.me/submissions/1e61852b-1334-4632-b33a-a8cdc33522d5

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

/-- A nonnegative scalar flow with F(0)=0 and a local linear upper bound on
the derivative cannot leave zero. The argument only needs the bound on the
initial segment up to the first hit of a small level. -/
private theorem eq_zero_of_local_linear_growth (f d : ℝ → ℝ) (C ε : ℝ)
    (hε : 0 < ε) (hf0 : f 0 = 0) (hf : ∀ s ≥ 0, 0 ≤ f s)
    (hd : ∀ s ≥ 0, HasDerivWithinAt f (d s) (Ici (0 : ℝ)) s)
    (hle : ∀ s ≥ 0, f s < ε → d s ≤ C * f s) :
    ∀ t ≥ 0, f t = 0 := by
  intro t ht
  by_contra hn
  have hft : 0 < f t := (hf t ht).lt_of_ne (Ne.symm hn)
  let a := min (f t) (ε / 2)
  have ha : 0 < a := lt_min hft (by positivity)
  have haε : a < ε := (min_le_right ..).trans_lt (by linarith)
  have hcc : ContinuousOn f (Ici (0 : ℝ)) :=
    fun s hs => (hd s hs).continuousWithinAt
  have hsub {s : ℝ} : Icc (0 : ℝ) s ⊆ Ici 0 := fun _ h => h.1
  have hclosed : IsClosed (Icc (0 : ℝ) t ∩ f ⁻¹' {a}) :=
    by
      obtain ⟨B, hB, hEq⟩ := (continuousOn_iff_isClosed.mp (hcc.mono (hsub (s := t))))
        {a} isClosed_singleton
      rw [inter_comm, hEq]
      exact hB.inter isClosed_Icc
  have hcompact : IsCompact (Icc (0 : ℝ) t ∩ f ⁻¹' {a}) :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hnonempty : (Icc (0 : ℝ) t ∩ f ⁻¹' {a}).Nonempty := by
    have h : a ∈ Icc (f 0) (f t) :=
      ⟨by rw [hf0]; exact ha.le, min_le_left ..⟩
    obtain ⟨s, hs, hsa⟩ := intermediate_value_Icc ht (hcc.mono hsub) h
    exact ⟨s, hs, hsa⟩
  obtain ⟨τ, hτ⟩ := hcompact.exists_isLeast hnonempty
  have hfτ : f τ = a := hτ.1.2
  have hτ0 : 0 ≤ τ := hτ.1.1.1
  have hleτ : ∀ s ∈ Icc (0 : ℝ) τ, f s ≤ a := by
    intro s hs
    by_contra hh
    have h : a ∈ Icc (f 0) (f s) := ⟨by rw [hf0]; exact ha.le, (lt_of_not_ge hh).le⟩
    obtain ⟨z, hz, hza⟩ := intermediate_value_Icc hs.1 (hcc.mono hsub) h
    have hzle : τ ≤ z := hτ.2 ⟨⟨hz.1, hz.2.trans (hs.2.trans hτ.1.1.2)⟩, hza⟩
    have heq : s = τ := hs.2.antisymm (hzle.trans hz.2)
    exact hh (by rw [heq, hfτ])
  let g : ℝ → ℝ := fun s => Real.exp (-C * s) * f s
  let g' : ℝ → ℝ := fun s => Real.exp (-C * s) * (d s - C * f s)
  have hg : AntitoneOn g (Icc (0 : ℝ) τ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc ..)
    · exact (by fun_prop : Continuous (fun s : ℝ => Real.exp (-C * s))).continuousOn.mul
        (hcc.mono hsub)
    · rw [interior_Icc]
      intro s hs
      have he : HasDerivWithinAt (fun t : ℝ => Real.exp (-C * t))
          (Real.exp (-C * s) * (-C)) (Ioo 0 τ) s := by
        simpa using (((hasDerivAt_id s).const_mul (-C)).exp.hasDerivWithinAt
          (s := Ioo (0 : ℝ) τ))
      have hder := he.mul ((hd s hs.1.le).mono (fun _ hz => hz.1.le))
      apply hder.congr_deriv
      dsimp [g']
      ring
    · rw [interior_Icc]
      intro s hs
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      apply sub_nonpos.mpr
      exact hle s hs.1.le ((hleτ s ⟨hs.1.le, hs.2.le⟩).trans_lt haε)
  have hfin : g τ ≤ g 0 := hg ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
  have hgτ : 0 < g τ := by
    dsimp [g]
    rw [hfτ]
    exact mul_pos (Real.exp_pos _) ha
  have hg0 : g 0 = 0 := by simp [g, hf0]
  linarith

/-- The finite-right-slope sufficiency in Theorem 10.3. The zero-parameter
cumulant is trapped at zero by an integrating factor and gives finite mass
under every starting law. No path or Markov hypotheses are needed here. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hT : HasIdentifiedMechanism Y T) (hkill : T.killing = 0)
    (r : ℝ) (hr : HasRightSlope (Mechanism.psi T) (r : EReal)) :
    ConservativePopulation Y := by
  rcases hT with ⟨u, hu, hlap⟩
  have hzero : Mechanism.psi T 0 = 0 := by
    simp [Mechanism.psi, Mechanism.jumpIntegrand, hkill]
  have hs : Tendsto (fun s : Time => Mechanism.psi T s / (s : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (𝓝 r) := by
    apply EReal.tendsto_coe.mp
    simpa only [HasRightSlope, hzero, EReal.coe_div, EReal.coe_zero, sub_zero] using hr
  let C := |r| + 1
  have hEv : ∀ᶠ s in 𝓝[>] (0 : Time), |Mechanism.psi T s / (s : ℝ)| < C :=
    ((continuous_abs.continuousAt.tendsto).comp hs).eventually_lt_const
      (by dsimp [C]; linarith)
  obtain ⟨b, hb, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  have hbr : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b from hb)
  have u0 : ∀ t ≥ 0, u t 0 = 0 := by
    apply eq_zero_of_local_linear_growth (d := fun s => -Mechanism.psi T (Real.toNNReal (u s 0)))
      (fun s => u s 0) C (b : ℝ) hbr (by simpa using hu.1 0)
      (fun s hs => (hu.2 s hs 0).1) (fun s hs => (hu.2 s hs 0).2)
    intro s hs hsb
    have hnonneg := (hu.2 s hs 0).1
    by_cases hn : u s 0 = 0
    · simp [hn, hzero]
    have hpos : 0 < u s 0 := hnonneg.lt_of_ne (Ne.symm hn)
    have ht : Real.toNNReal (u s 0) ∈ Ioo (0 : Time) b :=
      ⟨Real.toNNReal_pos.mpr hpos, by
        change (Real.toNNReal (u s 0) : ℝ) < (b : ℝ)
        rwa [Real.coe_toNNReal _ hnonneg]⟩
    have h := hbound ht
    change |Mechanism.psi T (Real.toNNReal (u s 0)) / (Real.toNNReal (u s 0) : ℝ)| < C at h
    rw [Real.coe_toNNReal _ hnonneg, abs_div, abs_of_pos hpos] at h
    exact (neg_le_abs _).trans ((div_lt_iff₀ hpos).mp h).le
  intro x t
  have hv : laplace Y x t 0 = 1 := by
    rw [hlap, u0 _ (NNReal.coe_nonneg _)]
    simp [expNegMass]
  have hm : MeasurableSet {ω | Y.process t ω ≠ ⊤} :=
    (Y.measurable_coordinate t (measurableSet_singleton (⊤ : Mass))).compl
  have hEq : (fun ω => expNegMass 0 (Y.process t ω)) =
      Set.indicator {ω | Y.process t ω ≠ ⊤} (1 : Ω → Mass) := by
    funext ω
    by_cases hfin : Y.process t ω = ⊤ <;> simp [hfin, expNegMass]
  rwa [laplace, hEq, lintegral_indicator_one hm] at hv
