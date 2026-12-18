-- Prove2me | solution 1 for AuctionsExperiments.theorem_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:14:37.546553+00:00
-- url     : https://prove2.me/submissions/433acebb-6809-46ec-9631-84c5583965b2

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff
import Definitions.hex_69.hex_dc.Def_AuctionsExperiments_Lehmann
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL
open AuctionsExperiments
def GoodBid (E : ValueFamily) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ∈ E.Θ, ContinuousOn (β θ) (E.I θ) ∧ StrictMonoOn (β θ) (E.I θ) ∧ ∀ v ∈ E.I θ, 0 ≤ β θ v
def payoff {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ)
    (H : ℝ → Measure X) (σ : X → ℝ) : ℝ :=
  ∫ θ, ∫ x, D.u (σ x) θ ∂(H θ) ∂q0
def kap (e : EReal) : ℝ := if e = ⊤ then 2 else Real.arctan e.toReal
def GridRule (n : ℕ) (σ : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ g : Finset ℝ, ∀ x y : Fin n → ℝ, (∀ i, ∀ t ∈ g, (x i ≤ t ↔ y i ≤ t)) → σ x = σ y
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PL1
open AuctionsExperiments
theorem A_isCompact {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, _⟩ | ⟨a₀, a₁, _, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
theorem A_measurableSet {Θ : Set ℝ} (D : MonotoneDP Θ) : MeasurableSet D.A :=
  (A_isCompact D).isClosed.measurableSet
theorem A_nonempty {Θ : Set ℝ} (D : MonotoneDP Θ) : D.A.Nonempty := by
  rcases D.A_cases with ⟨_, h⟩ | ⟨a₀, a₁, h0, h⟩
  · exact h
  · exact ⟨a₀, by rw [h]; exact ⟨le_rfl, h0⟩⟩
def ut {Θ : Set ℝ} (D : MonotoneDP Θ) : ℝ × ℝ → ℝ :=
  by classical exact (D.A ×ˢ Θ).piecewise (fun z => D.u z.1 z.2) (fun _ => 0)
theorem ut_measurable {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) : Measurable (ut D) := by
  classical
  unfold ut
  exact D.u_continuousOn.measurable_piecewise continuousOn_const
    ((A_measurableSet D).prod hΘ.isClosed.measurableSet)
theorem ut_eq {Θ : Set ℝ} (D : MonotoneDP Θ) {a θ : ℝ} (ha : a ∈ D.A) (hθ : θ ∈ Θ) :
    ut D (a, θ) = D.u a θ := by
  classical
  unfold ut
  rw [Set.piecewise_eq_of_mem]
  exact ⟨ha, hθ⟩
theorem bound_nonneg {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M := by
  obtain ⟨C, hC⟩ := ((A_isCompact D).prod hΘ).exists_bound_of_continuousOn D.u_continuousOn
  refine ⟨max C 0, le_max_right _ _, fun a ha θ hθ => ?_⟩
  have := hC (a, θ) ⟨ha, hθ⟩
  simp only [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)
theorem inner_bound {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (D : MonotoneDP Θ) {M : ℝ}
    (hM : ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M) (H : ℝ → Measure X)
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ)) (σ : X → ℝ) (hσA : ∀ x, σ x ∈ D.A)
    {θ : ℝ} (hθ : θ ∈ Θ) : |∫ x, D.u (σ x) θ ∂(H θ)| ≤ M := by
  have := hprob θ hθ
  have := norm_integral_le_of_norm_le_const (μ := H θ) (f := fun x => D.u (σ x) θ) (C := M)
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hM (σ x) (hσA x) θ hθ)
  simpa [Real.norm_eq_abs] using this
theorem outer_bound {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) {M : ℝ}
    (hM : ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M) (H : ℝ → Measure X)
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ)) (σ : X → ℝ) (hσA : ∀ x, σ x ∈ D.A) :
    |payoff D q0 H σ| ≤ M := by
  have hae : ∀ᵐ θ ∂q0, θ ∈ Θ := by
    rw [ae_iff]; exact hq0
  have := norm_integral_le_of_norm_le_const (μ := q0)
    (f := fun θ => ∫ x, D.u (σ x) θ ∂(H θ)) (C := M)
    (hae.mono fun θ hθ => by simpa [Real.norm_eq_abs] using inner_bound D hM H hprob σ hσA hθ)
  simpa [Real.norm_eq_abs, payoff] using this
end AEL.PL1
namespace AEL
open AuctionsExperiments
theorem exists_bound {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    ∃ M : ℝ, ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M := by
  obtain ⟨M, -, hM⟩ := PL1.bound_nonneg hΘ D
  exact ⟨M, hM⟩
theorem payoff_integrand_aesm {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (hΘ : IsCompact Θ)
    (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ)
    (H : ℝ → Measure X) (hH : ∃ H' : ℝ → Measure X, Measurable H' ∧ ∀ θ ∈ Θ, H' θ = H θ)
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ)) (σ : X → ℝ) (hσ : Measurable σ)
    (hσA : ∀ x, σ x ∈ D.A) :
    AEStronglyMeasurable (fun θ => ∫ x, D.u (σ x) θ ∂(H θ)) q0 := by
  classical
  obtain ⟨H', hH'm, hH'⟩ := hH
  have hΘm : MeasurableSet Θ := hΘ.isClosed.measurableSet
  let κf : ℝ → Measure X := fun θ => if θ ∈ Θ then H' θ else 0
  have hκm : Measurable κf := Measurable.ite hΘm hH'm measurable_const
  let κ : Kernel ℝ X := ⟨κf, hκm⟩
  have : IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun θ => ?_⟩⟩
    change κf θ univ ≤ 1
    by_cases hθ : θ ∈ Θ
    · simp only [κf, if_pos hθ, hH' θ hθ]
      have := hprob θ hθ
      simp
    · simp [κf, if_neg hθ]
  have hsm : StronglyMeasurable fun θ => ∫ x, PL1.ut D (σ x, θ) ∂κ θ := by
    apply StronglyMeasurable.integral_kernel_prod_right (f := fun θ x => PL1.ut D (σ x, θ))
    apply Measurable.stronglyMeasurable
    exact (PL1.ut_measurable hΘ D).comp ((hσ.comp measurable_snd).prodMk measurable_fst)
  refine hsm.aestronglyMeasurable.congr ?_
  have hae : ∀ᵐ θ ∂q0, θ ∈ Θ := by
    rw [ae_iff]; exact hq0
  filter_upwards [hae] with θ hθ
  change ∫ x, PL1.ut D (σ x, θ) ∂κf θ = _
  simp only [κf, if_pos hθ, hH' θ hθ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => PL1.ut_eq D (hσA x) hθ)
theorem payoff_le_of_ae {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] {Θ : Set ℝ}
    (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hH₁ : ∃ H' : ℝ → Measure X₁, Measurable H' ∧ ∀ θ ∈ Θ, H' θ = H₁ θ)
    (hH₂ : ∃ H' : ℝ → Measure X₂, Measurable H' ∧ ∀ θ ∈ Θ, H' θ = H₂ θ)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ)) (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (σ₁ : X₁ → ℝ) (hσ₁ : Measurable σ₁) (hσ₁A : ∀ x, σ₁ x ∈ D.A)
    (σ₂ : X₂ → ℝ) (hσ₂ : Measurable σ₂) (hσ₂A : ∀ x, σ₂ x ∈ D.A)
    (h : ∀ᵐ θ ∂q0, ∫ x, D.u (σ₂ x) θ ∂(H₂ θ) ≤ ∫ x, D.u (σ₁ x) θ ∂(H₁ θ)) :
    payoff D q0 H₂ σ₂ ≤ payoff D q0 H₁ σ₁ := by
  obtain ⟨M, -, hM⟩ := PL1.bound_nonneg hΘ D
  have hae : ∀ᵐ θ ∂q0, θ ∈ Θ := by
    rw [ae_iff]; exact hq0
  have i1 : Integrable (fun θ => ∫ x, D.u (σ₁ x) θ ∂(H₁ θ)) q0 :=
    Integrable.of_bound (payoff_integrand_aesm hΘ q0 hq0 D H₁ hH₁ hprob₁ σ₁ hσ₁ hσ₁A) M
      (hae.mono fun θ hθ => by
        simpa [Real.norm_eq_abs] using PL1.inner_bound D hM H₁ hprob₁ σ₁ hσ₁A hθ)
  have i2 : Integrable (fun θ => ∫ x, D.u (σ₂ x) θ ∂(H₂ θ)) q0 :=
    Integrable.of_bound (payoff_integrand_aesm hΘ q0 hq0 D H₂ hH₂ hprob₂ σ₂ hσ₂ hσ₂A) M
      (hae.mono fun θ hθ => by
        simpa [Real.norm_eq_abs] using PL1.inner_bound D hM H₂ hprob₂ σ₂ hσ₂A hθ)
  exact integral_mono_ae i2 i1 h
theorem valueOfInfo_le_of_approx {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ))
    (h : ∀ σ₂ : X₂ → ℝ, Measurable σ₂ → (∀ x, σ₂ x ∈ D.A) → ∀ ε : ℝ, 0 < ε →
      ∃ σ₁ : X₁ → ℝ, Measurable σ₁ ∧ (∀ x, σ₁ x ∈ D.A) ∧
        payoff D q0 H₂ σ₂ ≤ payoff D q0 H₁ σ₁ + ε) :
    valueOfInfo D q0 H₂ ≤ valueOfInfo D q0 H₁ := by
  obtain ⟨M, -, hM⟩ := PL1.bound_nonneg hΘ D
  obtain ⟨a, ha⟩ := PL1.A_nonempty D
  have hbdd : BddAbove (range fun σ : {σ : X₁ → ℝ // Measurable σ ∧ ∀ x, σ x ∈ D.A} =>
      ∫ θ, ∫ x, D.u (σ.1 x) θ ∂(H₁ θ) ∂q0) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact (le_abs_self _).trans (PL1.outer_bound q0 hq0 D hM H₁ hprob₁ σ.1 σ.2.2)
  have : Nonempty {σ : X₂ → ℝ // Measurable σ ∧ ∀ x, σ x ∈ D.A} :=
    ⟨⟨fun _ => a, measurable_const, fun _ => ha⟩⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  unfold valueOfInfo
  refine ciSup_le fun σ₂ => ?_
  obtain ⟨σ₁, hσ₁, hσ₁A, hle⟩ := h σ₂.1 σ₂.2.1 σ₂.2.2 ε hε
  have := le_ciSup hbdd (⟨σ₁, hσ₁, hσ₁A⟩ : {σ : X₁ → ℝ // Measurable σ ∧ ∀ x, σ x ∈ D.A})
  unfold payoff at hle
  exact hle.trans (by linarith)
theorem iidBids_measurable_on (n : ℕ) {Θ : Set ℝ} (hΘ : MeasurableSet Θ) (G : ℝ → Measure ℝ)
    (hG : Measurable G) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (G θ)) :
    ∃ H' : ℝ → Measure (Fin n → ℝ), Measurable H' ∧ ∀ θ ∈ Θ, H' θ = iidBids n G θ := by
  classical
  let G' : ℝ → Measure ℝ := fun θ => if θ ∈ Θ then G θ else Measure.dirac 0
  have hG'm : Measurable G' := Measurable.ite hΘ hG measurable_const
  have hG'p : ∀ θ, IsProbabilityMeasure (G' θ) := fun θ => by
    by_cases hθ : θ ∈ Θ
    · simp only [G', if_pos hθ]; exact hprob θ hθ
    · simp only [G', if_neg hθ]; infer_instance
  refine ⟨fun θ => Measure.pi (fun _ : Fin n => G' θ), ?_, fun θ hθ => ?_⟩
  · refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
      isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    refine Finset.measurable_prod _ fun i _ => ?_
    have hsi : MeasurableSet (s i) := hs i (mem_univ i)
    exact (Measure.measurable_coe hsi).comp hG'm
  · simp [iidBids, G', if_pos hθ]
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PL2
open AuctionsExperiments
theorem upper_classify {W : Set ℝ} (hW : IsUpperSet W) :
    W = ∅ ∨ W = univ ∨ W = Ici (sInf W) ∨ W = Ioi (sInf W) := by
  rcases W.eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  by_cases hb : BddBelow W
  · have h1 : Ioi (sInf W) ⊆ W := fun x hx => by
      obtain ⟨w, hw, hwx⟩ := exists_lt_of_csInf_lt hne hx
      exact hW hwx.le hw
    have h2 : W ⊆ Ici (sInf W) := fun w hw => csInf_le hb hw
    by_cases hl : sInf W ∈ W
    · refine Or.inr (Or.inr (Or.inl (subset_antisymm h2 fun x hx => ?_)))
      exact hW hx hl
    · refine Or.inr (Or.inr (Or.inr (subset_antisymm (fun w hw => ?_) h1)))
      rcases (mem_Ici.mp (h2 hw)).eq_or_lt with h | h
      · rw [h] at hl; exact absurd hw hl
      · exact h
  · refine Or.inr (Or.inl (eq_univ_of_forall fun x => ?_))
    rw [not_bddBelow_iff] at hb
    obtain ⟨w, hw, hwx⟩ := hb x
    exact hW hwx.le hw
theorem Ioi_eq_iUnion (l c : ℝ) (hc : 0 < c) :
    Ioi l = ⋃ n : ℕ, Ici (l + c / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_Ioi, mem_iUnion, mem_Ici]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (c / (x - l))
    refine ⟨n, ?_⟩
    have hxl : 0 < x - l := by linarith
    have : c / ((n : ℝ) + 1) ≤ x - l := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hxl] at hn
      nlinarith
    linarith
  · rintro ⟨n, hn⟩
    have : 0 < c / ((n : ℝ) + 1) := by positivity
    linarith
theorem Ici_mono_seq (l c : ℝ) (hc : 0 < c) :
    Monotone fun n : ℕ => Ici (l + c / ((n : ℝ) + 1)) := by
  intro n m hnm
  apply Ici_subset_Ici.mpr
  have : c / ((m : ℝ) + 1) ≤ c / ((n : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  linarith
theorem Ici_eq_iInter (r c : ℝ) (hc : 0 < c) :
    Ici r = ⋂ n : ℕ, Ici (r - c / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_Ici, mem_iInter]
  constructor
  · intro hx n
    have : 0 < c / ((n : ℝ) + 1) := by positivity
    linarith
  · intro h
    by_contra hx
    push Not at hx
    obtain ⟨n, hn⟩ := exists_nat_gt (c / (r - x))
    have hxr : 0 < r - x := by linarith
    have : c / ((n : ℝ) + 1) < r - x := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hxr] at hn
      nlinarith
    have := h n
    linarith
theorem Ici_anti_seq (r c : ℝ) (hc : 0 < c) :
    Antitone fun n : ℕ => Ici (r - c / ((n : ℝ) + 1)) := by
  intro n m hnm
  apply Ici_subset_Ici.mpr
  have : c / ((m : ℝ) + 1) ≤ c / ((n : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  linarith
theorem C1 (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (p : ℝ)
    (hlow : ∀ a ≤ p, μ₂ (Ici a) ≤ μ₁ (Ici a)) {W : Set ℝ} (hW : IsUpperSet W) (hp : p ∈ W) :
    μ₂ W ≤ μ₁ W := by
  rcases upper_classify hW with h | h | h | h
  · rw [h] at hp; exact absurd hp (notMem_empty p)
  · rw [h]; simp
  · rw [h] at hp ⊢; exact hlow _ hp
  · rw [h] at hp ⊢
    set l := sInf W
    have hlp : 0 < p - l := by simp only [mem_Ioi] at hp; linarith
    rw [Ioi_eq_iUnion l (p - l) hlp, (Ici_mono_seq l (p - l) hlp).measure_iUnion,
      (Ici_mono_seq l (p - l) hlp).measure_iUnion]
    refine iSup_mono fun n => hlow _ ?_
    have : (p - l) / ((n : ℝ) + 1) ≤ p - l :=
      div_le_self hlp.le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    linarith
theorem C2 (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (p : ℝ)
    (hhigh : ∀ a, p < a → μ₁ (Ioi a) ≤ μ₂ (Ici a)) {W : Set ℝ} (hW : IsUpperSet W)
    (hp : p ∉ W) : μ₁ W ≤ μ₂ W := by
  rcases upper_classify hW with h | h | h | h
  · rw [h]; simp
  · rw [h] at hp; exact absurd (mem_univ p) hp
  · rw [h] at hp ⊢
    set r := sInf W
    have hrp : 0 < r - p := by simp only [mem_Ici, not_le] at hp; linarith
    have hc : 0 < (r - p) / 2 := by linarith
    have key : μ₂ (Ici r) = ⨅ n : ℕ, μ₂ (Ici (r - (r - p) / 2 / ((n : ℝ) + 1))) := by
      rw [← (Ici_anti_seq r ((r - p) / 2) hc).measure_iInter
        (fun n => measurableSet_Ici.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
        ← Ici_eq_iInter r ((r - p) / 2) hc]
    rw [key]
    refine le_iInf fun n => ?_
    have h1 : (r - p) / 2 / ((n : ℝ) + 1) ≤ (r - p) / 2 :=
      div_le_self hc.le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    have h2 : 0 < (r - p) / 2 / ((n : ℝ) + 1) := by positivity
    have hq : p < r - (r - p) / 2 / ((n : ℝ) + 1) := by linarith
    have hq' : r - (r - p) / 2 / ((n : ℝ) + 1) < r := by linarith
    calc μ₁ (Ici r) ≤ μ₁ (Ioi (r - (r - p) / 2 / ((n : ℝ) + 1))) :=
          measure_mono fun x hx => lt_of_lt_of_le hq' hx
      _ ≤ μ₂ (Ici (r - (r - p) / 2 / ((n : ℝ) + 1))) := hhigh _ hq
  · rw [h] at hp ⊢
    set r := sInf W
    have hrp : p ≤ r := by simp only [mem_Ioi, not_lt] at hp; exact hp
    rw [Ioi_eq_iUnion r 1 one_pos, (Ici_mono_seq r 1 one_pos).measure_iUnion]
    refine iSup_le fun n => ?_
    have hq : r < r + 1 / ((n : ℝ) + 1) := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    calc μ₁ (Ici (r + 1 / ((n : ℝ) + 1)))
        ≤ μ₁ (Ioi (r + 1 / ((n : ℝ) + 1) - (1 / ((n : ℝ) + 1)) / 2)) := by
          apply measure_mono
          intro x hx
          simp only [mem_Ici, mem_Ioi] at hx ⊢
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      _ ≤ μ₂ (Ici (r + 1 / ((n : ℝ) + 1) - (1 / ((n : ℝ) + 1)) / 2)) := by
          apply hhigh
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      _ ≤ μ₂ (⋃ n : ℕ, Ici (r + 1 / ((n : ℝ) + 1))) := by
          rw [← Ioi_eq_iUnion r 1 one_pos]
          apply measure_mono
          intro x hx
          simp only [mem_Ici, mem_Ioi] at hx ⊢
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
theorem peak_max {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) {a : ℝ} (ha : a ∈ D.A) :
    D.u a θ ≤ D.u (D.peak θ) θ := by
  have hp := D.peak_mem θ hθ
  rcases le_total a (D.peak θ) with h | h
  · exact (D.strictMonoOn_below θ hθ).monotoneOn ⟨ha, h⟩ ⟨hp, mem_Iic.mpr le_rfl⟩ h
  · exact (D.strictAntiOn_above θ hθ).antitoneOn ⟨hp, mem_Ici.mpr le_rfl⟩ ⟨ha, h⟩ h
theorem split_sets {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) (s : ℝ)
    (hs : s < D.u (D.peak θ) θ) :
    ∃ W₁ W₂ : Set ℝ, IsUpperSet W₁ ∧ IsUpperSet W₂ ∧ D.peak θ ∈ W₁ ∧ D.peak θ ∉ W₂ ∧
      W₂ ⊆ W₁ ∧ {a | a ∈ D.A ∧ s < D.u a θ} = (W₁ \ W₂) ∩ D.A := by
  set p := D.peak θ
  have hpA := D.peak_mem θ hθ
  set T := {a | a ∈ D.A ∧ s < D.u a θ}
  set R := {a | a ∈ D.A ∧ p < a ∧ D.u a θ ≤ s}
  refine ⟨{x | ∃ t ∈ T, t ≤ x}, {x | ∃ r ∈ R, r ≤ x}, ?_, ?_, ⟨p, ⟨hpA, hs⟩, le_rfl⟩, ?_, ?_, ?_⟩
  · rintro x y hxy ⟨t, ht, htx⟩; exact ⟨t, ht, htx.trans hxy⟩
  · rintro x y hxy ⟨t, ht, htx⟩; exact ⟨t, ht, htx.trans hxy⟩
  · rintro ⟨r, hr, hrp⟩; exact absurd hr.2.1 (not_lt.mpr hrp)
  · rintro x ⟨r, hr, hrx⟩; exact ⟨p, ⟨hpA, hs⟩, hr.2.1.le.trans hrx⟩
  · ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_sdiff]
    constructor
    · rintro ⟨ha, hsa⟩
      refine ⟨⟨⟨a, ⟨ha, hsa⟩, le_rfl⟩, ?_⟩, ha⟩
      rintro ⟨r, ⟨hrA, hpr, hrs⟩, hra⟩
      have : D.u a θ ≤ D.u r θ :=
        (D.strictAntiOn_above θ hθ).antitoneOn ⟨hrA, hpr.le⟩ ⟨ha, hpr.le.trans hra⟩ hra
      linarith
    · rintro ⟨⟨⟨t, ⟨htA, hts⟩, hta⟩, hnR⟩, ha⟩
      refine ⟨ha, ?_⟩
      rcases le_or_gt a p with hap | hap
      · have : D.u t θ ≤ D.u a θ :=
          (D.strictMonoOn_below θ hθ).monotoneOn ⟨htA, hta.trans hap⟩ ⟨ha, hap⟩ hta
        linarith
      · by_contra hc
        exact hnR ⟨a, ⟨ha, hap, not_lt.mp hc⟩, le_rfl⟩
theorem measure_split (μ : Measure ℝ) [IsFiniteMeasure μ] {A W₁ W₂ : Set ℝ} (hA : μ Aᶜ = 0)
    (hW₂ : MeasurableSet W₂) (h21 : W₂ ⊆ W₁) :
    μ ((W₁ \ W₂) ∩ A) + μ W₂ = μ W₁ := by
  rw [measure_inter_conull hA, ← measure_union disjoint_sdiff_left hW₂,
    sdiff_union_of_subset h21]
theorem T_le {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ D.Aᶜ = 0) (h₂ : μ₂ D.Aᶜ = 0)
    (hlow : ∀ a ≤ D.peak θ, μ₂ (Ici a) ≤ μ₁ (Ici a))
    (hhigh : ∀ a, D.peak θ < a → μ₁ (Ioi a) ≤ μ₂ (Ici a)) (s : ℝ) :
    μ₂ {a | a ∈ D.A ∧ s < D.u a θ} ≤ μ₁ {a | a ∈ D.A ∧ s < D.u a θ} := by
  by_cases hs : s < D.u (D.peak θ) θ
  · obtain ⟨W₁, W₂, hW₁, hW₂, hp1, hp2, h21, hT⟩ := split_sets D hθ s hs
    rw [hT]
    have m2 : MeasurableSet W₂ := hW₂.ordConnected.measurableSet
    have e1 := measure_split μ₁ h₁ m2 h21
    have e2 := measure_split μ₂ h₂ m2 h21
    have c1 := C1 μ₁ μ₂ _ hlow hW₁ hp1
    have c2 := C2 μ₁ μ₂ _ hhigh hW₂ hp2
    have : μ₂ ((W₁ \ W₂) ∩ D.A) + μ₂ W₂ ≤ μ₁ ((W₁ \ W₂) ∩ D.A) + μ₂ W₂ :=
      calc _ = μ₂ W₁ := e2
        _ ≤ μ₁ W₁ := c1
        _ = μ₁ ((W₁ \ W₂) ∩ D.A) + μ₁ W₂ := e1.symm
        _ ≤ _ := by gcongr
    exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).mp this
  · have : {a | a ∈ D.A ∧ s < D.u a θ} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro ha
      exact (peak_max D hθ ha).trans (not_lt.mp hs)
    rw [this]; simp
theorem A_isCompact {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, _⟩ | ⟨a₀, a₁, _, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
theorem A_measurableSet {Θ : Set ℝ} (D : MonotoneDP Θ) : MeasurableSet D.A :=
  (A_isCompact D).isClosed.measurableSet
theorem u_contOn {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) :
    ContinuousOn (fun a => D.u a θ) D.A :=
  D.u_continuousOn.comp (f := fun a : ℝ => (a, θ))
    (Continuous.continuousOn (by fun_prop)) fun a ha => ⟨ha, hθ⟩
def gsh {Θ : Set ℝ} (D : MonotoneDP Θ) (θ M : ℝ) : ℝ → ℝ :=
  by classical exact D.A.piecewise (fun a => D.u a θ + M) (fun _ => 0)
theorem gsh_measurable {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) (M : ℝ) :
    Measurable (gsh D θ M) := by
  classical
  unfold gsh
  exact ((u_contOn D hθ).add continuousOn_const).measurable_piecewise continuousOn_const
    (A_measurableSet D)
theorem gsh_of_mem {Θ : Set ℝ} (D : MonotoneDP Θ) (θ M : ℝ) {a : ℝ} (ha : a ∈ D.A) :
    gsh D θ M a = D.u a θ + M := by
  classical
  unfold gsh; rw [piecewise_eq_of_mem _ _ _ ha]
theorem gsh_of_not_mem {Θ : Set ℝ} (D : MonotoneDP Θ) (θ M : ℝ) {a : ℝ} (ha : a ∉ D.A) :
    gsh D θ M a = 0 := by
  classical
  unfold gsh; rw [piecewise_eq_of_notMem _ _ _ ha]
theorem integral_u_eq {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) {M : ℝ}
    (hM : ∀ a ∈ D.A, |D.u a θ| ≤ M) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hA : μ D.Aᶜ = 0) :
    Integrable (gsh D θ M) μ ∧ (∀ a, 0 ≤ gsh D θ M a) ∧
      ∫ a, D.u a θ ∂μ = ∫ a, gsh D θ M a ∂μ - M := by
  have hnn : ∀ a, 0 ≤ gsh D θ M a := fun a => by
    by_cases ha : a ∈ D.A
    · rw [gsh_of_mem D θ M ha]; have := hM a ha; have := neg_abs_le (D.u a θ); linarith
    · rw [gsh_of_not_mem D θ M ha]
  have hint : Integrable (gsh D θ M) μ := by
    refine Integrable.of_bound (gsh_measurable D hθ M).aestronglyMeasurable (2 * M)
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn a)]
    by_cases ha : a ∈ D.A
    · rw [gsh_of_mem D θ M ha]; have := hM a ha; have := le_abs_self (D.u a θ); linarith
    · rw [gsh_of_not_mem D θ M ha]; have := hM _ (D.peak_mem θ hθ)
      have := abs_nonneg (D.u (D.peak θ) θ); linarith
  refine ⟨hint, hnn, ?_⟩
  have hae : ∀ᵐ a ∂μ, a ∈ D.A := by rw [ae_iff]; exact hA
  have e : ∫ a, D.u a θ ∂μ = ∫ a, (gsh D θ M a - M) ∂μ := by
    refine integral_congr_ae (hae.mono fun a ha => ?_)
    simp only [gsh_of_mem D θ M ha]; ring
  rw [e, integral_sub hint (integrable_const M)]
  simp
theorem level_le {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) (M : ℝ)
    (hnn : ∀ a, 0 ≤ gsh D θ M a)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ D.Aᶜ = 0) (h₂ : μ₂ D.Aᶜ = 0)
    (hlow : ∀ a ≤ D.peak θ, μ₂ (Ici a) ≤ μ₁ (Ici a))
    (hhigh : ∀ a, D.peak θ < a → μ₁ (Ioi a) ≤ μ₂ (Ici a)) (t : ℝ) :
    μ₂ {a | t < gsh D θ M a} ≤ μ₁ {a | t < gsh D θ M a} := by
  by_cases ht : t < 0
  · have : {a | t < gsh D θ M a} = univ := eq_univ_of_forall fun a => ht.trans_le (hnn a)
    rw [this]; simp
  · have : {a | t < gsh D θ M a} = {a | a ∈ D.A ∧ t - M < D.u a θ} := by
      ext a
      simp only [mem_ofPred_eq]
      by_cases ha : a ∈ D.A
      · rw [gsh_of_mem D θ M ha]
        constructor
        · intro h; exact ⟨ha, by linarith⟩
        · intro h; linarith [h.2]
      · rw [gsh_of_not_mem D θ M ha]
        constructor
        · intro h; exact absurd h ht
        · intro h; exact absurd h.1 ha
    rw [this]
    exact T_le D hθ μ₁ μ₂ h₁ h₂ hlow hhigh _
theorem exists_countable_coinitial (B : Set ℝ) :
    ∃ C : Set ℝ, C ⊆ B ∧ C.Countable ∧ ∀ b ∈ B, ∃ c ∈ C, c ≤ b := by
  classical
  let f : ℚ → Set ℝ := fun q => if h : (B ∩ Iio (q : ℝ)).Nonempty then {h.some} else ∅
  let L : Set ℝ := {b | b ∈ B ∧ ∀ b' ∈ B, b ≤ b'}
  refine ⟨(⋃ q, f q) ∪ L, ?_, ?_, ?_⟩
  · rintro c (hc | hc)
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hc
      simp only [f] at hq
      split_ifs at hq with h
      · rw [mem_singleton_iff] at hq; rw [hq]; exact h.some_mem.1
      · exact absurd hq (notMem_empty c)
    · exact hc.1
  · refine (countable_iUnion fun q => ?_).union ?_
    · simp only [f]; split_ifs
      · exact countable_singleton _
      · exact countable_empty
    · refine Subsingleton.countable fun x hx y hy => le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  · intro b hb
    by_cases hL : ∀ b' ∈ B, b ≤ b'
    · exact ⟨b, Or.inr ⟨hb, hL⟩, le_rfl⟩
    · push Not at hL
      obtain ⟨b', hb', hlt⟩ := hL
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have h : (B ∩ Iio (q : ℝ)).Nonempty := ⟨b', hb', hq1⟩
      refine ⟨h.some, Or.inl (mem_iUnion.mpr ⟨q, ?_⟩), (h.some_mem.2.le.trans hq2.le)⟩
      simp only [f, dif_pos h, mem_singleton_iff]
def Lo {Θ : Set ℝ} (D : MonotoneDP Θ) (a : ℝ) : Set ℝ := {θ | θ ∈ Θ ∧ D.peak θ < a}
def tt {Θ : Set ℝ} (D : MonotoneDP Θ) (a : ℝ) : ℝ := sSup (Lo D a)
def Ea {X₂ : Type*} (σ : X₂ → ℝ) (N : Set X₂) (a : ℝ) : Set X₂ := {x | a ≤ σ x} \ N
def Ep {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (σ : X₂ → ℝ) (N : Set X₂) (a : ℝ) : Set X₁ :=
  by classical exact
    if (Lo D a).Nonempty then (upperClosure (φ (tt D a) '' Ea σ N a) : Set X₁) else univ
def sig1 {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (σ : X₂ → ℝ) (N : Set X₂) (x : X₁) : ℝ :=
  sSup {a | a ∈ D.A ∧ x ∈ Ep D φ σ N a}
theorem Ep_of_empty {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) {a : ℝ} (h : ¬ (Lo D a).Nonempty) :
    Ep D φ σ N a = univ := by
  classical
  unfold Ep; rw [if_neg h]
theorem Ep_of_ne {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) {a : ℝ} (h : (Lo D a).Nonempty) :
    Ep D φ σ N a = (upperClosure (φ (tt D a) '' Ea σ N a) : Set X₁) := by
  classical
  unfold Ep; rw [if_pos h]
theorem Lo_bdd {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (a : ℝ) : BddAbove (Lo D a) :=
  hΘ.bddAbove.mono fun _ h => h.1
theorem tt_mem {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) {a : ℝ}
    (h : (Lo D a).Nonempty) : tt D a ∈ Θ := by
  have := csSup_mem_closure h (Lo_bdd hΘ D a)
  have hc : closure (Lo D a) ⊆ Θ := closure_minimal (fun _ h => h.1) hΘ.isClosed
  exact hc this
theorem tt_le {Θ : Set ℝ} (D : MonotoneDP Θ) {a θ : ℝ} (hθ : θ ∈ Θ) (ha : a ≤ D.peak θ)
    (h : (Lo D a).Nonempty) : tt D a ≤ θ := by
  refine csSup_le h fun θ' ⟨hθ', hlt⟩ => ?_
  by_contra hc
  push Not at hc
  have := D.peak_monotoneOn hθ hθ' hc.le
  linarith
theorem le_tt {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) {a θ : ℝ} (h : θ ∈ Lo D a) :
    θ ≤ tt D a :=
  le_csSup (Lo_bdd hΘ D a) h
theorem Lo_mono {Θ : Set ℝ} (D : MonotoneDP Θ) {a a' : ℝ} (h : a ≤ a') : Lo D a ⊆ Lo D a' :=
  fun _ hθ => ⟨hθ.1, hθ.2.trans_le h⟩
theorem Ep_anti {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (σ : X₂ → ℝ) (N : Set X₂) {a a' : ℝ} (h : a ≤ a') :
    Ep D φ σ N a' ⊆ Ep D φ σ N a := by
  by_cases ha : (Lo D a).Nonempty
  · have ha' : (Lo D a').Nonempty := ha.mono (Lo_mono D h)
    rw [Ep_of_ne D φ σ N ha, Ep_of_ne D φ σ N ha']
    intro z hz
    rw [SetLike.mem_coe, mem_upperClosure] at hz ⊢
    obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ := hz
    have htt : tt D a ≤ tt D a' :=
      csSup_le_csSup (Lo_bdd hΘ D a') ha (Lo_mono D h)
    refine ⟨φ (tt D a) x, ⟨x, ⟨h.trans hx.1, hx.2⟩, rfl⟩, ?_⟩
    exact (hφmono _ (tt_mem hΘ D ha') _ (tt_mem hΘ D ha) htt x).trans hxz
  · rw [Ep_of_empty D φ σ N ha]; exact subset_univ _
theorem Ep_measurable {X₁ X₂ : Type*} [PartialOrder X₁] [MeasurableSpace X₁] {Θ : Set ℝ}
    (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁)) (a : ℝ) :
    MeasurableSet (Ep D φ σ N a) := by
  by_cases ha : (Lo D a).Nonempty
  · rw [Ep_of_ne D φ σ N ha]; exact hmeas _ (tt_mem hΘ D ha) a
  · rw [Ep_of_empty D φ σ N ha]; exact MeasurableSet.univ
theorem A_isCompact' {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, _⟩ | ⟨a₀, a₁, _, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
theorem A_nonempty {Θ : Set ℝ} (D : MonotoneDP Θ) : D.A.Nonempty := by
  rcases D.A_cases with ⟨_, h⟩ | ⟨a₀, a₁, h0, h⟩
  · exact h
  · exact ⟨a₀, by rw [h]; exact ⟨le_rfl, h0⟩⟩
theorem S_nonempty {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) (x : X₁) :
    {a | a ∈ D.A ∧ x ∈ Ep D φ σ N a}.Nonempty := by
  have hm := (A_isCompact' D).sInf_mem (A_nonempty D)
  refine ⟨sInf D.A, hm, ?_⟩
  rw [Ep_of_empty D φ σ N]
  · exact mem_univ x
  · rintro ⟨θ, hθ, hlt⟩
    have := csInf_le (A_isCompact' D).bddBelow (D.peak_mem θ hθ)
    linarith
theorem S_bdd {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) (x : X₁) :
    BddAbove {a | a ∈ D.A ∧ x ∈ Ep D φ σ N a} :=
  (A_isCompact' D).bddAbove.mono fun _ h => h.1
theorem sig1_mem {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) (x : X₁) : sig1 D φ σ N x ∈ D.A := by
  have := csSup_mem_closure (S_nonempty D φ σ N x) (S_bdd D φ σ N x)
  have hc : closure {a | a ∈ D.A ∧ x ∈ Ep D φ σ N a} ⊆ D.A :=
    closure_minimal (fun _ h => h.1) (A_isCompact' D).isClosed
  exact hc this
theorem le_sig1 {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ} (D : MonotoneDP Θ)
    (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) {x : X₁} {a : ℝ} (ha : a ∈ D.A)
    (hx : x ∈ Ep D φ σ N a) : a ≤ sig1 D φ σ N x :=
  le_csSup (S_bdd D φ σ N x) ⟨ha, hx⟩
theorem mem_Ep_of_lt {X₁ X₂ : Type*} [Preorder X₁] {Θ : Set ℝ}
    (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁) (σ : X₂ → ℝ) (N : Set X₂) {x : X₁} {a : ℝ} (h : a < sig1 D φ σ N x) :
    ∃ b, b ∈ D.A ∧ a < b ∧ x ∈ Ep D φ σ N b := by
  obtain ⟨b, ⟨hbA, hb⟩, hab⟩ := exists_lt_of_lt_csSup (S_nonempty D φ σ N x) h
  exact ⟨b, hbA, hab, hb⟩
theorem sig1_measurable {X₁ X₂ : Type*} [PartialOrder X₁] [MeasurableSpace X₁] {Θ : Set ℝ}
    (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (σ : X₂ → ℝ) (N : Set X₂)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁)) :
    Measurable (sig1 D φ σ N) := by
  refine measurable_of_Ioi fun a => ?_
  obtain ⟨C, hCB, hCc, hC⟩ := exists_countable_coinitial (D.A ∩ Ioi a)
  have : sig1 D φ σ N ⁻¹' Ioi a = ⋃ c ∈ C, Ep D φ σ N c := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨b, hbA, hab, hb⟩ := mem_Ep_of_lt D φ σ N h
      obtain ⟨c, hcC, hcb⟩ := hC b ⟨hbA, hab⟩
      exact ⟨c, hcC, Ep_anti hΘ D φ hφmono σ N hcb hb⟩
    · rintro ⟨c, hcC, hc⟩
      exact lt_of_lt_of_le (hCB hcC).2 (le_sig1 D φ σ N (hCB hcC).1 hc)
  rw [this]
  exact MeasurableSet.biUnion hCc fun c _ => Ep_measurable hΘ D φ σ N hmeas c
theorem B1_low {X₁ X₂ : Type*} [PartialOrder X₁] [MeasurableSpace X₁] [MeasurableSpace X₂]
    {Θ : Set ℝ} (hΘ : IsCompact Θ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ))
    (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (σ : X₂ → ℝ) (N : Set X₂)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁))
    {θ a : ℝ} (hθ : θ ∈ Θ) (ha : a ≤ D.peak θ) :
    H₂ θ (Ea σ N a) ≤ H₁ θ (Ep D φ σ N a) := by
  by_cases hne : (Lo D a).Nonempty
  · rw [hrel θ hθ _ (Ep_measurable hΘ D φ σ N hmeas a)]
    apply measure_mono
    intro x hx
    rw [mem_preimage, Ep_of_ne D φ σ N hne, SetLike.mem_coe, mem_upperClosure]
    exact ⟨φ (tt D a) x, ⟨x, hx, rfl⟩,
      hφmono θ hθ _ (tt_mem hΘ D hne) (tt_le D hθ ha hne) x⟩
  · rw [Ep_of_empty D φ σ N hne]
    have := hprob₁ θ hθ; have := hprob₂ θ hθ
    simp only [measure_univ]
    exact prob_le_one
theorem B1_high {X₁ X₂ : Type*} [PartialOrder X₁] [PartialOrder X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂]
    {Θ : Set ℝ} (hΘ : IsCompact Θ) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (D : MonotoneDP Θ) (φ : ℝ → X₂ → X₁)
    (hφemb : ∀ θ ∈ Θ, ∃ S : Set X₂, MeasurableSet S ∧ H₂ θ Sᶜ = 0 ∧
      ∀ z : X₂, ∀ x ∈ S, φ θ z ≤ φ θ x → z ≤ x)
    (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (σ : X₂ → ℝ) (N : Set X₂) (hmono : ∀ x z, z ≤ x → x ∉ N → z ∉ N → σ z ≤ σ x)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁))
    {θ a : ℝ} (hθ : θ ∈ Θ) (ha : D.peak θ < a) (hN : H₂ θ N = 0) :
    H₁ θ (Ep D φ σ N a) ≤ H₂ θ {x | a ≤ σ x} := by
  have hLo : θ ∈ Lo D a := ⟨hθ, ha⟩
  have hne : (Lo D a).Nonempty := ⟨θ, hLo⟩
  obtain ⟨S, -, hS0, hS⟩ := hφemb θ hθ
  rw [hrel θ hθ _ (Ep_measurable hΘ D φ σ N hmeas a)]
  calc H₂ θ (φ θ ⁻¹' Ep D φ σ N a) ≤ H₂ θ ({x | a ≤ σ x} ∪ N ∪ Sᶜ) := by
        apply measure_mono
        intro x hx
        rw [mem_preimage, Ep_of_ne D φ σ N hne, SetLike.mem_coe, mem_upperClosure] at hx
        obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hx
        by_cases hxN : x ∈ N
        · exact Or.inl (Or.inr hxN)
        by_cases hxS : x ∈ S
        · left; left
          have h1 : φ θ z ≤ φ (tt D a) z :=
            hφmono _ (tt_mem hΘ D hne) θ hθ (le_tt hΘ D hLo) z
          have hzx' : z ≤ x := hS z x hxS (h1.trans hzx)
          exact hz.1.trans (hmono x z hzx' hxN hz.2)
        · exact Or.inr hxS
    _ ≤ H₂ θ ({x | a ≤ σ x} ∪ N) + H₂ θ Sᶜ := measure_union_le _ _
    _ ≤ H₂ θ {x | a ≤ σ x} + H₂ θ N + H₂ θ Sᶜ := by gcongr; exact measure_union_le _ _
    _ = H₂ θ {x | a ≤ σ x} := by rw [hN, hS0]; simp
theorem u_aesm {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) (μ : Measure ℝ)
    (hA : μ D.Aᶜ = 0) : AEStronglyMeasurable (fun a => D.u a θ) μ := by
  have hae : ∀ᵐ a ∂μ, a ∈ D.A := by rw [ae_iff]; exact hA
  refine (gsh_measurable D hθ 0).aestronglyMeasurable.congr (hae.mono fun a ha => ?_)
  simp only [gsh_of_mem D θ 0 ha, add_zero]
theorem exists_astar {Θ : Set ℝ} (D : MonotoneDP Θ) {θ a : ℝ} (hθ : θ ∈ Θ) (ha : a ≤ D.peak θ) :
    ∃ a' ∈ D.A, a ≤ a' ∧ a' ≤ D.peak θ ∧ ∀ b ∈ D.A, a ≤ b → a' ≤ b := by
  have hK : IsCompact (D.A ∩ Ici a) := (A_isCompact D).inter_right isClosed_Ici
  have hne : (D.A ∩ Ici a).Nonempty := ⟨D.peak θ, D.peak_mem θ hθ, ha⟩
  have hm := hK.sInf_mem hne
  refine ⟨sInf (D.A ∩ Ici a), hm.1, hm.2, csInf_le hK.bddBelow ⟨D.peak_mem θ hθ, ha⟩,
    fun b hb hab => csInf_le hK.bddBelow ⟨hb, hab⟩⟩
theorem preimage_Ici_eq {Y : Type*} {Θ : Set ℝ} (D : MonotoneDP Θ) (f : Y → ℝ)
    (hf : ∀ y, f y ∈ D.A) {a a' : ℝ} (haa : a ≤ a') (hmin : ∀ b ∈ D.A, a ≤ b → a' ≤ b) :
    f ⁻¹' Ici a = f ⁻¹' Ici a' := by
  ext y
  simp only [mem_preimage, mem_Ici]
  exact ⟨fun h => hmin _ (hf y) h, fun h => haa.trans h⟩
end AEL.PL2
namespace AEL
open AuctionsExperiments
theorem singlePeak_integral_le {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ D.Aᶜ = 0) (h₂ : μ₂ D.Aᶜ = 0)
    (hlow : ∀ a ≤ D.peak θ, μ₂ (Ici a) ≤ μ₁ (Ici a))
    (hhigh : ∀ a, D.peak θ < a → μ₁ (Ioi a) ≤ μ₂ (Ici a)) :
    ∫ a, D.u a θ ∂μ₂ ≤ ∫ a, D.u a θ ∂μ₁ := by
  obtain ⟨M, hM⟩ := (PL2.A_isCompact D).exists_bound_of_continuousOn (PL2.u_contOn D hθ)
  simp only [Real.norm_eq_abs] at hM
  obtain ⟨i1, hnn, e1⟩ := PL2.integral_u_eq D hθ hM μ₁ h₁
  obtain ⟨i2, -, e2⟩ := PL2.integral_u_eq D hθ hM μ₂ h₂
  rw [e1, e2]
  suffices h : ∫ a, PL2.gsh D θ M a ∂μ₂ ≤ ∫ a, PL2.gsh D θ M a ∂μ₁ by linarith
  have hm := PL2.gsh_measurable D hθ M
  have nn : ∀ μ : Measure ℝ, 0 ≤ᵐ[μ] PL2.gsh D θ M := fun μ =>
    Filter.Eventually.of_forall hnn
  rw [integral_eq_lintegral_of_nonneg_ae (nn _) hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (nn _) hm.aestronglyMeasurable]
  apply ENNReal.toReal_mono i1.lintegral_lt_top.ne
  rw [lintegral_eq_lintegral_meas_lt μ₂ (nn _) hm.aemeasurable,
    lintegral_eq_lintegral_meas_lt μ₁ (nn _) hm.aemeasurable]
  exact lintegral_mono fun t => PL2.level_le D hθ M hnn μ₁ μ₂ h₁ h₂ hlow hhigh t
theorem transport {X₁ X₂ : Type*} [PartialOrder X₁] [PartialOrder X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] {Θ : Set ℝ} (hΘ : IsCompact Θ) (H₁ : ℝ → Measure X₁)
    (H₂ : ℝ → Measure X₂) (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ))
    (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (φ : ℝ → X₂ → X₁) (hφm : ∀ θ ∈ Θ, Measurable (φ θ))
    (hφemb : ∀ θ ∈ Θ, ∃ S : Set X₂, MeasurableSet S ∧ H₂ θ Sᶜ = 0 ∧
      ∀ z : X₂, ∀ x ∈ S, φ θ z ≤ φ θ x → z ≤ x)
    (hφmono : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (D : MonotoneDP Θ) (σ : X₂ → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A)
    (N : Set X₂) (hN : MeasurableSet N) (hmono : ∀ x z, z ≤ x → x ∉ N → z ∉ N → σ z ≤ σ x)
    (hmeas : ∀ θ ∈ Θ, ∀ a : ℝ,
      MeasurableSet (upperClosure (φ θ '' ({x | a ≤ σ x} \ N)) : Set X₁)) :
    ∃ σ₁ : X₁ → ℝ, Measurable σ₁ ∧ (∀ x, σ₁ x ∈ D.A) ∧
      ∀ θ ∈ Θ, H₂ θ N = 0 → ∫ x, D.u (σ x) θ ∂(H₂ θ) ≤ ∫ x, D.u (σ₁ x) θ ∂(H₁ θ) := by
  have hσ₁ := PL2.sig1_measurable hΘ D φ hφmono σ N hmeas
  have hσ₁A := PL2.sig1_mem D φ σ N
  refine ⟨PL2.sig1 D φ σ N, hσ₁, hσ₁A, ?_⟩
  intro θ hθ hN0
  have := hprob₁ θ hθ
  have := hprob₂ θ hθ
  set σ₁ := PL2.sig1 D φ σ N with hσ₁def
  have hAm := PL2.A_measurableSet D
  have : IsProbabilityMeasure ((H₁ θ).map σ₁) := Measure.isProbabilityMeasure_map hσ₁.aemeasurable
  have : IsProbabilityMeasure ((H₂ θ).map σ) := Measure.isProbabilityMeasure_map hσ.aemeasurable
  have h₁ : (H₁ θ).map σ₁ D.Aᶜ = 0 := by
    rw [Measure.map_apply hσ₁ hAm.compl]
    have : σ₁ ⁻¹' D.Aᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx (hσ₁A x)
    rw [this, measure_empty]
  have h₂ : (H₂ θ).map σ D.Aᶜ = 0 := by
    rw [Measure.map_apply hσ hAm.compl]
    have : σ ⁻¹' D.Aᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx (hσA x)
    rw [this, measure_empty]
  rw [← integral_map hσ₁.aemeasurable (PL2.u_aesm D hθ _ h₁),
    ← integral_map hσ.aemeasurable (PL2.u_aesm D hθ _ h₂)]
  apply singlePeak_integral_le D hθ _ _ h₁ h₂
  · intro a ha
    rw [Measure.map_apply hσ measurableSet_Ici, Measure.map_apply hσ₁ measurableSet_Ici]
    obtain ⟨a', ha'A, haa, ha'p, hmin⟩ := PL2.exists_astar D hθ ha
    rw [PL2.preimage_Ici_eq D σ hσA haa hmin, PL2.preimage_Ici_eq D σ₁ hσ₁A haa hmin]
    calc H₂ θ (σ ⁻¹' Ici a') ≤ H₂ θ (PL2.Ea σ N a' ∪ N) := by
          apply measure_mono
          intro x hx
          by_cases hxN : x ∈ N
          · exact Or.inr hxN
          · exact Or.inl ⟨hx, hxN⟩
      _ ≤ H₂ θ (PL2.Ea σ N a') + H₂ θ N := measure_union_le _ _
      _ = H₂ θ (PL2.Ea σ N a') := by rw [hN0, add_zero]
      _ ≤ H₁ θ (PL2.Ep D φ σ N a') :=
          PL2.B1_low hΘ H₁ H₂ hprob₁ hprob₂ D φ hφmono hrel σ N hmeas hθ ha'p
      _ ≤ H₁ θ (σ₁ ⁻¹' Ici a') := measure_mono fun x hx => PL2.le_sig1 D φ σ N ha'A hx
  · intro a ha
    rw [Measure.map_apply hσ measurableSet_Ici, Measure.map_apply hσ₁ measurableSet_Ioi]
    calc H₁ θ (σ₁ ⁻¹' Ioi a) ≤ H₁ θ (PL2.Ep D φ σ N a) := by
          apply measure_mono
          intro x hx
          obtain ⟨b, -, hab, hb⟩ := PL2.mem_Ep_of_lt D φ σ N (show a < σ₁ x from hx)
          exact PL2.Ep_anti hΘ D φ hφmono σ N hab.le hb
      _ ≤ H₂ θ {x | a ≤ σ x} :=
          PL2.B1_high hΘ H₁ H₂ D φ hφemb hφmono hrel σ N hmono hmeas hθ ha hN0
      _ = H₂ θ (σ ⁻¹' Ici a) := rfl
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PL3
open AuctionsExperiments
lemma A_isClosed {Θ : Set ℝ} (D : MonotoneDP Θ) : IsClosed D.A := by
  rcases D.A_cases with ⟨hf, -⟩ | ⟨a₀, a₁, -, h⟩
  · exact hf.isClosed
  · rw [h]; exact isClosed_Icc
lemma A_isCompact {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, -⟩ | ⟨a₀, a₁, -, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
lemma bound {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M := by
  obtain ⟨C, hC⟩ := ((A_isCompact D).prod hΘ).exists_bound_of_continuousOn D.u_continuousOn
  refine ⟨max C 0, le_max_right _ _, fun a ha θ' hθ => ?_⟩
  have := hC (a, θ') ⟨ha, hθ⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)
lemma u_contOn {Θ : Set ℝ} (D : MonotoneDP Θ) {c : ℝ} (hc : c ∈ D.A) :
    ContinuousOn (fun θ => D.u c θ) Θ :=
  D.u_continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hθ => ⟨hc, hθ⟩)
lemma ae_mem {Θ : Set ℝ} {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0) : ∀ᵐ θ ∂q0, θ ∈ Θ :=
  ae_iff.2 hq0
lemma u_aesm {Θ : Set ℝ} (hΘ : IsCompact Θ) {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) {c : ℝ} (hc : c ∈ D.A) :
    AEStronglyMeasurable (fun θ => D.u c θ) q0 := by
  have := (u_contOn D hc).aestronglyMeasurable (μ := q0) hΘ.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem hq0)] at this
lemma integrable_mul {q0 : Measure ℝ} {f : ℝ → ℝ} (hf : AEStronglyMeasurable f q0) {C : ℝ}
    (hC : ∀ᵐ θ ∂q0, |f θ| ≤ C) {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞) :
    Integrable (fun θ => f θ * (v θ).toReal) q0 :=
  (integrable_toReal_of_lintegral_ne_top hv.aemeasurable hvf).bdd_mul hf
    (by simpa [Real.norm_eq_abs] using hC)
lemma split {q0 : Measure ℝ} {f : ℝ → ℝ} (hf : AEStronglyMeasurable f q0) {C : ℝ}
    (hC : ∀ᵐ θ ∂q0, |f θ| ≤ C) {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞) :
    ∫ θ, f θ * (v θ).toReal ∂q0 = (∫⁻ θ, ENNReal.ofReal (f θ) * v θ ∂q0).toReal
      - (∫⁻ θ, ENNReal.ofReal (-f θ) * v θ ∂q0).toReal := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_mul hf hC hv hvf)]
  have hlt := ae_lt_top hv hvf
  congr 2
  · apply lintegral_congr_ae
    filter_upwards [hlt] with θ hθ
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hθ.ne]
  · apply lintegral_congr_ae
    filter_upwards [hlt] with θ hθ
    rw [← neg_mul, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hθ.ne]
lemma fin {q0 : Measure ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ᵐ θ ∂q0, |f θ| ≤ C) {v : ℝ → ℝ≥0∞} (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞) :
    ∫⁻ θ, ENNReal.ofReal (f θ) * v θ ∂q0 ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hvf) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hC] with θ hθ
  gcongr
  exact (le_abs_self _).trans hθ
lemma fin_neg {q0 : Measure ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ᵐ θ ∂q0, |f θ| ≤ C) {v : ℝ → ℝ≥0∞} (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞) :
    ∫⁻ θ, ENNReal.ofReal (-f θ) * v θ ∂q0 ≠ ∞ :=
  fin (f := fun θ => -f θ) (by filter_upwards [hC] with θ hθ; rwa [abs_neg]) hvf
lemma min_mem' {A : Set ℝ} {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) : min x y ∈ A := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption
lemma max_mem' {A : Set ℝ} {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) : max x y ∈ A := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption
lemma A_bddBelow {Θ : Set ℝ} (D : MonotoneDP Θ) : BddBelow D.A :=
  (A_isCompact D).bddBelow
lemma exists_c {Θ : Set ℝ} (D : MonotoneDP Θ) {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A)
    (hab : b < a) {U : Set ℝ} (hUΘ : U ⊆ Θ) (hUup : ∀ x ∈ U, ∀ y ∈ Θ, x ≤ y → y ∈ U) :
    ∃ c ∈ D.A, b ≤ c ∧ c ≤ a ∧ (∀ θ ∈ U, D.u b θ ≤ D.u c θ) ∧
      (∀ θ ∈ Θ, θ ∉ U → D.u a θ ≤ D.u c θ) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨a, ha, hab.le, le_rfl, by simp, fun θ _ _ => le_rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = sInf (D.peak '' U) := ⟨_, rfl⟩
  have hsub : D.peak '' U ⊆ D.A := by
    rintro _ ⟨θ, hθ, rfl⟩; exact D.peak_mem θ (hUΘ hθ)
  have hbdd : BddBelow (D.peak '' U) := (A_bddBelow D).mono hsub
  have hc₀A : c₀ ∈ D.A := by
    rw [hc₀]
    exact (A_isClosed D).closure_subset_iff.2 hsub (csInf_mem_closure (hne.image _) hbdd)
  have hpU : ∀ θ ∈ U, c₀ ≤ D.peak θ := fun θ hθ => hc₀ ▸ csInf_le hbdd ⟨θ, hθ, rfl⟩
  have hpUc : ∀ θ ∈ Θ, θ ∉ U → D.peak θ ≤ c₀ := by
    intro θ hθ hθU
    rw [hc₀]
    apply le_csInf (hne.image _)
    rintro _ ⟨θ', hθ', rfl⟩
    apply D.peak_monotoneOn hθ (hUΘ hθ')
    by_contra hlt
    exact hθU (hUup θ' hθ' θ hθ (le_of_not_ge hlt))
  have hmA : min c₀ a ∈ D.A := min_mem' hc₀A ha
  refine ⟨max b (min c₀ a), max_mem' hb hmA, le_max_left _ _,
    max_le hab.le (min_le_right _ _), ?_, ?_⟩
  · intro θ hθ
    rcases max_choice b (min c₀ a) with h | h
    · rw [h]
    · rw [h]
      have hbm : b ≤ min c₀ a := h ▸ le_max_left b (min c₀ a)
      have hle : min c₀ a ≤ D.peak θ := (min_le_left _ _).trans (hpU θ hθ)
      exact (D.strictMonoOn_below θ (hUΘ hθ)).monotoneOn ⟨hb, hbm.trans hle⟩ ⟨hmA, hle⟩ hbm
  · intro θ hθ hθU
    rcases min_choice c₀ a with h | h
    · rw [h]
      have hpc : D.peak θ ≤ max b c₀ := (hpUc θ hθ hθU).trans (le_max_right _ _)
      have hca : max b c₀ ≤ a := by
        have := max_le hab.le (min_le_right c₀ a); rwa [h] at this
      exact (D.strictAntiOn_above θ hθ).antitoneOn ⟨max_mem' hb hc₀A, hpc⟩
        ⟨ha, hpc.trans hca⟩ hca
    · rw [h, max_eq_right hab.le]
lemma diff_aesm {Θ : Set ℝ} (hΘ : IsCompact Θ) {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) {a c : ℝ} (ha : a ∈ D.A) (hc : c ∈ D.A) :
    AEStronglyMeasurable (fun θ => D.u a θ - D.u c θ) q0 :=
  (u_aesm hΘ hq0 D ha).sub (u_aesm hΘ hq0 D hc)
lemma diff_bound {Θ : Set ℝ} (hΘ : IsCompact Θ) {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) {M : ℝ} (hM : ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M)
    {a c : ℝ} (ha : a ∈ D.A) (hc : c ∈ D.A) :
    ∀ᵐ θ ∂q0, |D.u a θ - D.u c θ| ≤ 2 * M := by
  filter_upwards [ae_mem hq0] with θ hθ
  have h1 := hM a ha θ hθ
  have h2 := hM c hc θ hθ
  rw [abs_le] at *
  constructor <;> linarith
lemma integral_diff {Θ : Set ℝ} (hΘ : IsCompact Θ) {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0)
    (D : MonotoneDP Θ) {M : ℝ} (hM : ∀ a ∈ D.A, ∀ θ ∈ Θ, |D.u a θ| ≤ M)
    {v : ℝ → ℝ≥0∞} (hv : Measurable v) (hvf : ∫⁻ θ, v θ ∂q0 ≠ ∞)
    {a c : ℝ} (ha : a ∈ D.A) (hc : c ∈ D.A) :
    ∫ θ, (D.u a θ - D.u c θ) * (v θ).toReal ∂q0 =
      ∫ θ, D.u a θ * (v θ).toReal ∂q0 - ∫ θ, D.u c θ * (v θ).toReal ∂q0 := by
  have hbd : ∀ x ∈ D.A, ∀ᵐ θ ∂q0, |D.u x θ| ≤ M := fun x hx => by
    filter_upwards [ae_mem hq0] with θ hθ using hM x hx θ hθ
  simp_rw [sub_mul]
  exact integral_sub (integrable_mul (u_aesm hΘ hq0 D ha) (hbd a ha) hv hvf)
    (integrable_mul (u_aesm hΘ hq0 D hc) (hbd c hc) hv hvf)
lemma upper_real {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ)
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w' : ℝ → ℝ≥0∞)
    (hw' : Measurable w') (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0)
    {U : Set ℝ} (hUm : MeasurableSet U) (hUΘ : U ⊆ Θ)
    (hUup : ∀ x ∈ U, ∀ y ∈ Θ, x ≤ y → y ∈ U) :
    0 ≤ ∫ θ in U, (D.u a θ - D.u b θ) * (w' θ).toReal ∂q0 := by
  obtain ⟨M, -, hM⟩ := bound hΘ D
  obtain ⟨c, hcA, hbc, hca, hU, hUc⟩ := exists_c D ha hb hab hUΘ hUup
  have hFint := integrable_mul (diff_aesm hΘ hq0 D ha hcA) (diff_bound hΘ hq0 D hM ha hcA) hw' hw'f
  have hΔint := integrable_mul (diff_aesm hΘ hq0 D ha hb) (diff_bound hΘ hq0 D hM ha hb) hw' hw'f
  have h0 : 0 ≤ ∫ θ, (D.u a θ - D.u c θ) * (w' θ).toReal ∂q0 := by
    rw [integral_diff hΘ hq0 D hM hw' hw'f ha hcA]
    linarith [hopt c hcA hbc hca]
  have hcompl : ∫ θ in Uᶜ, (D.u a θ - D.u c θ) * (w' θ).toReal ∂q0 ≤ 0 := by
    apply integral_nonpos_of_ae
    rw [Filter.EventuallyLE, ae_restrict_iff' hUm.compl]
    filter_upwards [ae_mem hq0] with θ hθ hθU
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hUc θ hθ hθU]) ENNReal.toReal_nonneg
  have hmono : ∫ θ in U, (D.u a θ - D.u c θ) * (w' θ).toReal ∂q0 ≤
      ∫ θ in U, (D.u a θ - D.u b θ) * (w' θ).toReal ∂q0 :=
    setIntegral_mono_on hFint.integrableOn hΔint.integrableOn hUm (fun θ hθ =>
      mul_le_mul_of_nonneg_right (by linarith [hU θ hθ]) ENNReal.toReal_nonneg)
  linarith [integral_add_compl hUm hFint]
lemma upper_lint {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ)
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w' : ℝ → ℝ≥0∞)
    (hw' : Measurable w') (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0)
    {U : Set ℝ} (hUm : MeasurableSet U) (hUΘ : U ⊆ Θ)
    (hUup : ∀ x ∈ U, ∀ y ∈ Θ, x ≤ y → y ∈ U) :
    ∫⁻ θ, U.indicator (fun θ => ENNReal.ofReal (-(D.u a θ - D.u b θ)) * w' θ) θ ∂q0 ≤
      ∫⁻ θ, U.indicator (fun θ => ENNReal.ofReal (D.u a θ - D.u b θ) * w' θ) θ ∂q0 := by
  obtain ⟨M, hM0, hM⟩ := bound hΘ D
  have h := upper_real hΘ q0 hq0 D w' hw' hw'f ha hb hab hopt hUm hUΘ hUup
  set f : ℝ → ℝ := U.indicator (fun θ => D.u a θ - D.u b θ) with hf
  have hfm : AEStronglyMeasurable f q0 := (diff_aesm hΘ hq0 D ha hb).indicator hUm
  have hfb : ∀ᵐ θ ∂q0, |f θ| ≤ 2 * M := by
    filter_upwards [diff_bound hΘ hq0 D hM ha hb] with θ hθ
    by_cases hθU : θ ∈ U
    · simpa [hf, hθU] using hθ
    · simp [hf, hθU]; positivity
  have heq : ∫ θ in U, (D.u a θ - D.u b θ) * (w' θ).toReal ∂q0 =
      ∫ θ, f θ * (w' θ).toReal ∂q0 := by
    rw [← integral_indicator hUm]
    congr 1; funext θ
    by_cases hθU : θ ∈ U <;> simp [hf, hθU]
  rw [heq, split hfm hfb hw' hw'f] at h
  have e1 : ∀ θ, ENNReal.ofReal (f θ) * w' θ =
      U.indicator (fun θ => ENNReal.ofReal (D.u a θ - D.u b θ) * w' θ) θ := fun θ => by
    by_cases hθU : θ ∈ U <;> simp [hf, hθU]
  have e2 : ∀ θ, ENNReal.ofReal (-f θ) * w' θ =
      U.indicator (fun θ => ENNReal.ofReal (-(D.u a θ - D.u b θ)) * w' θ) θ := fun θ => by
    by_cases hθU : θ ∈ U <;> simp [hf, hθU]
  have fin1 := fin hfb hw'f
  have fin2 := fin_neg hfb hw'f
  simp_rw [e1, e2] at h fin1 fin2
  exact (ENNReal.toReal_le_toReal fin2 fin1).1 (by linarith)
lemma zero_region {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ)
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w w' : ℝ → ℝ≥0∞)
    (hw' : Measurable w') (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    (hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → w θ' * w' θ ≤ w θ * w' θ')
    (hpos : ∫⁻ θ, w' θ ∂q0 ≠ 0)
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0)
    {θ : ℝ} (hθ : θ ∈ Θ) (h0 : w' θ = 0) (hwθ : w θ ≠ 0) :
    D.u b θ ≤ D.u a θ := by
  by_cases hpa : a ≤ D.peak θ
  · exact (D.strictMonoOn_below θ hθ).monotoneOn ⟨hb, hab.le.trans hpa⟩ ⟨ha, hpa⟩ hab.le
  exfalso
  rw [not_le] at hpa
  obtain ⟨M, -, hM⟩ := bound hΘ D
  obtain ⟨c, hc⟩ : ∃ c, c = max b (D.peak θ) := ⟨_, rfl⟩
  have hcA : c ∈ D.A := hc ▸ max_mem' hb (D.peak_mem θ hθ)
  have hca : c < a := hc ▸ max_lt hab hpa
  have hbc : b ≤ c := hc ▸ le_max_left _ _
  have key : ∀ x ∈ Θ, w' x ≠ 0 → D.u a x < D.u c x := by
    intro x hx hx0
    have hxθ : x < θ := by
      by_contra hge
      rw [not_lt] at hge
      rcases hge.eq_or_lt with heq | hlt
      · exact hx0 (heq ▸ h0)
      · have := hMLR x hx θ hθ hlt
        rw [h0, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at this
        tauto
    have hpx : D.peak x ≤ c := (D.peak_monotoneOn hx hθ hxθ.le).trans (hc ▸ le_max_right _ _)
    exact (D.strictAntiOn_above x hx) ⟨hcA, hpx⟩ ⟨ha, hpx.trans hca.le⟩ hca
  have hint := integrable_mul (diff_aesm hΘ hq0 D hcA ha) (diff_bound hΘ hq0 D hM hcA ha) hw' hw'f
  have hlt := ae_lt_top hw' hw'f
  have hpos' : 0 < ∫ x, (D.u c x - D.u a x) * (w' x).toReal ∂q0 := by
    rw [integral_pos_iff_support_of_nonneg_ae _ hint]
    · rw [pos_iff_ne_zero]
      intro hsupp
      apply hpos
      have hae : ∀ᵐ x ∂q0, (D.u c x - D.u a x) * (w' x).toReal = 0 := ae_iff.2 hsupp
      have : w' =ᵐ[q0] 0 := by
        filter_upwards [hae, ae_mem hq0, hlt] with x hx hxΘ hxt
        by_contra hne
        have h1 := key x hxΘ hne
        have h2 : 0 < (w' x).toReal := ENNReal.toReal_pos hne hxt.ne
        have : 0 < (D.u c x - D.u a x) * (w' x).toReal := mul_pos (by linarith) h2
        simp only [Pi.zero_apply] at *
        linarith
      rw [lintegral_congr_ae this]; simp
    · filter_upwards [ae_mem hq0] with x hxΘ
      by_cases hx0 : w' x = 0
      · simp [hx0]
      · exact mul_nonneg (by linarith [key x hxΘ hx0]) ENNReal.toReal_nonneg
  rw [integral_diff hΘ hq0 D hM hw' hw'f hcA ha] at hpos'
  linarith [hopt c hcA hbc hca.le]
def Pset (Θ : Set ℝ) (w w' : ℝ → ℝ≥0∞) : Set ℝ :=
  Θ ∩ w' ⁻¹' {0}ᶜ ∩ w' ⁻¹' {∞}ᶜ ∩ w ⁻¹' {∞}ᶜ
lemma mem_Pset {Θ : Set ℝ} {w w' : ℝ → ℝ≥0∞} {x : ℝ} :
    x ∈ Pset Θ w w' ↔ x ∈ Θ ∧ w' x ≠ 0 ∧ w' x ≠ ∞ ∧ w x ≠ ∞ := by
  simp [Pset, and_assoc]
lemma Pset_meas {Θ : Set ℝ} (hΘ : MeasurableSet Θ) {w w' : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hw' : Measurable w') : MeasurableSet (Pset Θ w w') :=
  ((hΘ.inter (hw' (measurableSet_singleton 0)).compl).inter
    (hw' (measurableSet_singleton ∞)).compl).inter (hw (measurableSet_singleton ∞)).compl
lemma r_mono {Θ : Set ℝ} (w w' : ℝ → ℝ≥0∞)
    (hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → w θ' * w' θ ≤ w θ * w' θ')
    {x y : ℝ} (hx : x ∈ Pset Θ w w') (hy : y ∈ Pset Θ w w') (hxy : x ≤ y) :
    (w x).toReal / (w' x).toReal ≤ (w y).toReal / (w' y).toReal := by
  obtain ⟨hxΘ, hx0, hxt, hwx⟩ := mem_Pset.1 hx
  obtain ⟨hyΘ, hy0, hyt, hwy⟩ := mem_Pset.1 hy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h := hMLR y hyΘ x hxΘ hlt
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hwy hxt) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h'
  rw [div_le_div_iff₀ (ENNReal.toReal_pos hx0 hxt) (ENNReal.toReal_pos hy0 hyt)]
  exact h'
lemma r_id {Θ : Set ℝ} {w w' : ℝ → ℝ≥0∞} {x : ℝ} (hx : x ∈ Pset Θ w w') :
    w' x * ENNReal.ofReal ((w x).toReal / (w' x).toReal) = w x := by
  obtain ⟨-, h0, ht, hwt⟩ := mem_Pset.1 hx
  calc w' x * ENNReal.ofReal ((w x).toReal / (w' x).toReal)
      = ENNReal.ofReal (w' x).toReal * ENNReal.ofReal ((w x).toReal / (w' x).toReal) := by
        rw [ENNReal.ofReal_toReal ht]
    _ = ENNReal.ofReal ((w' x).toReal * ((w x).toReal / (w' x).toReal)) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
    _ = w x := by
        rw [mul_div_cancel₀ _ (ENNReal.toReal_pos h0 ht).ne', ENNReal.ofReal_toReal hwt]
lemma layer (q0 : Measure ℝ) (P : Set ℝ) (hP : MeasurableSet P) (r : ℝ → ℝ) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x) (w w' : ℝ → ℝ≥0∞) (hw' : Measurable w')
    (hid : ∀ x ∈ P, w' x * ENNReal.ofReal (r x) = w x)
    (ε : ℝ → ℝ≥0∞) (hε : AEMeasurable ε q0) :
    ∫⁻ x, P.indicator (fun x => ε x * w x) x ∂q0 =
      ∫⁻ t in Ioi 0, ∫⁻ x, ({x | t < r x} ∩ P).indicator (fun x => ε x * w' x) x ∂q0 := by
  have hg : AEMeasurable (P.indicator (fun x => ε x * w' x)) q0 :=
    (hε.mul hw'.aemeasurable).indicator hP
  have h1 := lintegral_eq_lintegral_meas_lt (q0.withDensity (P.indicator (fun x => ε x * w' x)))
    (f := r) (ae_of_all _ hr0) hr.aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hg hr.ennreal_ofReal.aemeasurable] at h1
  have e1 : ∀ x, P.indicator (fun x => ε x * w x) x =
      (P.indicator (fun x => ε x * w' x) * fun x => ENNReal.ofReal (r x)) x := by
    intro x
    by_cases hx : x ∈ P
    · simp [hx, mul_assoc, hid x hx]
    · simp [hx]
  rw [lintegral_congr e1, h1]
  refine lintegral_congr (fun t => ?_)
  rw [withDensity_apply _ (measurableSet_lt measurable_const hr), ← lintegral_indicator
    (measurableSet_lt measurable_const hr), indicator_indicator]
lemma level {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ)
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w w' : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hw' : Measurable w') (hwf : ∫⁻ θ, w θ ∂q0 ≠ ∞) (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    (hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → w θ' * w' θ ≤ w θ * w' θ')
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0) (t : ℝ) :
    ∫⁻ x, ({x | t < (w x).toReal / (w' x).toReal} ∩ Pset Θ w w').indicator
        (fun x => ENNReal.ofReal (-(D.u a x - D.u b x)) * w' x) x ∂q0 ≤
      ∫⁻ x, ({x | t < (w x).toReal / (w' x).toReal} ∩ Pset Θ w w').indicator
        (fun x => ENNReal.ofReal (D.u a x - D.u b x) * w' x) x ∂q0 := by
  set S := {x | t < (w x).toReal / (w' x).toReal} ∩ Pset Θ w w' with hS
  set U := Θ ∩ {y | ∃ s ∈ S, s ≤ y} with hU
  have hUm : MeasurableSet U := by
    refine hΘ.measurableSet.inter (IsUpperSet.ordConnected ?_).measurableSet
    rintro y z hyz ⟨s, hs, hsy⟩
    exact ⟨s, hs, hsy.trans hyz⟩
  have hUup : ∀ x ∈ U, ∀ y ∈ Θ, x ≤ y → y ∈ U := by
    rintro x ⟨-, s, hs, hsx⟩ y hy hxy
    exact ⟨hy, s, hs, hsx.trans hxy⟩
  have hae : ∀ ε : ℝ → ℝ≥0∞, S.indicator (fun x => ε x * w' x) =ᵐ[q0]
      U.indicator (fun x => ε x * w' x) := by
    intro ε
    filter_upwards [ae_mem hq0, ae_lt_top hw hwf, ae_lt_top hw' hw'f] with x hxΘ hwx hw'x
    by_cases hxS : x ∈ S
    · have hxU : x ∈ U := ⟨hxΘ, x, hxS, le_rfl⟩
      simp [hxS, hxU]
    · by_cases hxU : x ∈ U
      · by_cases h0 : w' x = 0
        · simp [hxS, hxU, h0]
        · exfalso
          apply hxS
          obtain ⟨s, hs, hsx⟩ := hxU.2
          have hxP : x ∈ Pset Θ w w' := mem_Pset.2 ⟨hxΘ, h0, hw'x.ne, hwx.ne⟩
          exact ⟨lt_of_lt_of_le hs.1 (r_mono w w' hMLR hs.2 hxP hsx), hxP⟩
      · simp [hxS, hxU]
  rw [lintegral_congr_ae (hae _), lintegral_congr_ae (hae _)]
  exact upper_lint hΘ q0 hq0 D w' hw' hw'f ha hb hab hopt hUm inter_subset_left hUup
end AEL.PL3
namespace AEL
open AuctionsExperiments
theorem argmax_shift {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsFiniteMeasure q0]
    (hq0 : q0 Θᶜ = 0) (D : MonotoneDP Θ) (w w' : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hw' : Measurable w') (hwf : ∫⁻ θ, w θ ∂q0 ≠ ∞) (hw'f : ∫⁻ θ, w' θ ∂q0 ≠ ∞)
    (hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → w θ' * w' θ ≤ w θ * w' θ')
    (hpos : ∫⁻ θ, w' θ ∂q0 ≠ 0)
    {a b : ℝ} (ha : a ∈ D.A) (hb : b ∈ D.A) (hab : b < a)
    (hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
      ∫ θ, D.u c θ * (w' θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w' θ).toReal ∂q0) :
    ∫ θ, D.u b θ * (w θ).toReal ∂q0 ≤ ∫ θ, D.u a θ * (w θ).toReal ∂q0 := by
  obtain ⟨M, -, hM⟩ := PL3.bound hΘ D
  have hlw := ae_lt_top hw hwf
  have hlw' := ae_lt_top hw' hw'f
  have hbd := PL3.diff_bound hΘ hq0 D hM ha hb
  have hsm := PL3.diff_aesm hΘ hq0 D ha hb
  rw [← sub_nonneg, ← PL3.integral_diff hΘ hq0 D hM hw hwf ha hb, PL3.split hsm hbd hw hwf,
    sub_nonneg, ENNReal.toReal_le_toReal (PL3.fin_neg hbd hwf) (PL3.fin hbd hwf)]
  have hPm := PL3.Pset_meas hΘ.measurableSet hw hw'
  have hrm : Measurable (fun x => (w x).toReal / (w' x).toReal) :=
    hw.ennreal_toReal.div hw'.ennreal_toReal
  have hr0 : ∀ x, 0 ≤ (w x).toReal / (w' x).toReal := fun x =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hεp : AEMeasurable (fun x => ENNReal.ofReal (D.u a x - D.u b x)) q0 :=
    hsm.aemeasurable.ennreal_ofReal
  have hεm : AEMeasurable (fun x => ENNReal.ofReal (-(D.u a x - D.u b x))) q0 :=
    hsm.aemeasurable.neg.ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (-(D.u a x - D.u b x)) * w x ∂q0
      = ∫⁻ x, (PL3.Pset Θ w w').indicator
          (fun x => ENNReal.ofReal (-(D.u a x - D.u b x)) * w x) x ∂q0 := by
        apply lintegral_congr_ae
        filter_upwards [PL3.ae_mem hq0, hlw, hlw'] with x hxΘ hwx hw'x
        by_cases hxP : x ∈ PL3.Pset Θ w w'
        · simp [hxP]
        · rw [indicator_of_notMem hxP]
          have h0 : w' x = 0 := by
            by_contra h0
            exact hxP (PL3.mem_Pset.2 ⟨hxΘ, h0, hw'x.ne, hwx.ne⟩)
          by_cases hw0 : w x = 0
          · simp [hw0]
          · have := PL3.zero_region hΘ q0 hq0 D w w' hw' hw'f hMLR hpos ha hb hab hopt hxΘ h0 hw0
            rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    _ = ∫⁻ t in Ioi 0, ∫⁻ x, ({x | t < (w x).toReal / (w' x).toReal} ∩ PL3.Pset Θ w w').indicator
          (fun x => ENNReal.ofReal (-(D.u a x - D.u b x)) * w' x) x ∂q0 :=
        PL3.layer q0 _ hPm _ hrm hr0 w w' hw' (fun x hx => PL3.r_id hx) _ hεm
    _ ≤ ∫⁻ t in Ioi 0, ∫⁻ x, ({x | t < (w x).toReal / (w' x).toReal} ∩ PL3.Pset Θ w w').indicator
          (fun x => ENNReal.ofReal (D.u a x - D.u b x) * w' x) x ∂q0 :=
        lintegral_mono (fun t => PL3.level hΘ q0 hq0 D w w' hw hw' hwf hw'f hMLR ha hb hab hopt t)
    _ = ∫⁻ x, (PL3.Pset Θ w w').indicator
          (fun x => ENNReal.ofReal (D.u a x - D.u b x) * w x) x ∂q0 :=
        (PL3.layer q0 _ hPm _ hrm hr0 w w' hw' (fun x hx => PL3.r_id hx) _ hεp).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (D.u a x - D.u b x) * w x ∂q0 :=
        lintegral_mono (fun x => indicator_le_self _ _ x)
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PL4
open AuctionsExperiments
theorem A_compact {Θ : Set ℝ} (D : MonotoneDP Θ) : IsCompact D.A := by
  rcases D.A_cases with ⟨hf, -⟩ | ⟨a₀, a₁, -, h⟩
  · exact hf.isCompact
  · rw [h]; exact isCompact_Icc
theorem A_nonempty {Θ : Set ℝ} (D : MonotoneDP Θ) : D.A.Nonempty := by
  rcases D.A_cases with ⟨-, hn⟩ | ⟨a₀, a₁, h0, h⟩
  · exact hn
  · rw [h]; exact nonempty_Icc.mpr h0
open Classical in
def ub {Θ : Set ℝ} (D : MonotoneDP Θ) (a θ : ℝ) : ℝ :=
  (D.A ×ˢ Θ).piecewise (fun z : ℝ × ℝ => D.u z.1 z.2) 0 (a, θ)
theorem ub_eq {Θ : Set ℝ} (D : MonotoneDP Θ) {a θ : ℝ} (ha : a ∈ D.A) (hθ : θ ∈ Θ) :
    ub D a θ = D.u a θ := by
  unfold ub; rw [piecewise_eq_of_mem]; exact ⟨ha, hθ⟩
theorem ub_measurable {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    Measurable (fun z : ℝ × ℝ => ub D z.1 z.2) := by
  classical
  have hm : MeasurableSet (D.A ×ˢ Θ) :=
    ((A_compact D).prod hΘ).isClosed.measurableSet
  have := ContinuousOn.measurable_piecewise (f := fun z : ℝ × ℝ => D.u z.1 z.2) (g := 0)
    D.u_continuousOn continuousOn_const hm
  convert this using 1
  funext z
  simp only [ub]
theorem ub_bound {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a θ, |ub D a θ| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound hΘ D
  refine ⟨max M 0, le_max_right _ _, fun a θ => ?_⟩
  classical
  unfold ub
  by_cases h : (a, θ) ∈ D.A ×ˢ Θ
  · rw [piecewise_eq_of_mem _ _ _ h]; exact le_trans (hM a h.1 θ h.2) (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]; simp
theorem ub_cont {Θ : Set ℝ} (D : MonotoneDP Θ) {θ : ℝ} (hθ : θ ∈ Θ) :
    ContinuousOn (fun a => ub D a θ) D.A := by
  have h1 : ContinuousOn (fun a => D.u a θ) D.A :=
    D.u_continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun a ha => ⟨ha, hθ⟩)
  exact h1.congr (fun a ha => ub_eq D ha hθ)
def amax (A : Set ℝ) (f : ℝ → ℝ) : ℝ := sSup {a ∈ A | ∀ c ∈ A, f c ≤ f a}
theorem amax_spec {A : Set ℝ} {f : ℝ → ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    (hf : ContinuousOn f A) : amax A f ∈ A ∧ ∀ c ∈ A, f c ≤ f (amax A f) := by
  obtain ⟨a₀, ha₀, hmax⟩ := hA.exists_isMaxOn hne hf
  have hset : {a ∈ A | ∀ c ∈ A, f c ≤ f a} = A ∩ f ⁻¹' Ici (f a₀) := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici]
    constructor
    · rintro ⟨ha, h⟩; exact ⟨ha, h a₀ ha₀⟩
    · rintro ⟨ha, h⟩; exact ⟨ha, fun c hc => le_trans (hmax hc) h⟩
  have hcl : IsClosed (A ∩ f ⁻¹' Ici (f a₀)) :=
    hf.preimage_isClosed_of_isClosed hA.isClosed isClosed_Ici
  have hc : IsCompact (A ∩ f ⁻¹' Ici (f a₀)) := hA.of_isClosed_subset hcl inter_subset_left
  have hn : (A ∩ f ⁻¹' Ici (f a₀)).Nonempty := ⟨a₀, ha₀, (le_refl (f a₀) : f a₀ ∈ Ici (f a₀))⟩
  have := hc.sSup_mem hn
  unfold amax
  rw [hset]
  exact ⟨this.1, fun c hc' => le_trans (hmax hc') this.2⟩
theorem le_amax {A : Set ℝ} {f : ℝ → ℝ} (hA : IsCompact A) {a : ℝ} (ha : a ∈ A)
    (hmax : ∀ c ∈ A, f c ≤ f a) : a ≤ amax A f :=
  le_csSup (hA.bddAbove.mono (fun _ h => h.1)) ⟨ha, hmax⟩
theorem le_amax_iff {A : Set ℝ} {f : ℝ → ℝ} (hA : IsCompact A) (hne : A.Nonempty)
    (hf : ContinuousOn f A) (c : ℝ) {tA tc : Set ℝ} (htA : tA ⊆ A) (htA' : A ⊆ closure tA)
    (htc : tc ⊆ A ∩ Ici c) (htc' : A ∩ Ici c ⊆ closure tc) :
    c ≤ amax A f ↔ ∀ n : ℕ, ∃ a ∈ tc, ∀ c' ∈ tA, f c' ≤ f a + 1 / ((n : ℝ) + 1) := by
  obtain ⟨hmem, hmx⟩ := amax_spec hA hne hf
  constructor
  · intro hc n
    have hεpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hin : amax A f ∈ closure tc := htc' ⟨hmem, hc⟩
    have hcont : ContinuousWithinAt f tc (amax A f) :=
      (hf (amax A f) hmem).mono (fun x hx => (htc hx).1)
    have h1 := hcont.mem_closure_image hin
    rw [Metric.mem_closure_iff] at h1
    obtain ⟨y, ⟨a, ha, rfl⟩, hd⟩ := h1 _ hεpos
    refine ⟨a, ha, fun c' hc' => ?_⟩
    have := hmx c' (htA hc')
    rw [Real.dist_eq] at hd
    have := (abs_lt.mp hd).2
    linarith
  · intro H
    have hK : IsCompact (A ∩ Ici c) := hA.inter_right isClosed_Ici
    obtain ⟨a1, ha1, -⟩ := H 0
    obtain ⟨a₀, ha₀, hmax⟩ := hK.exists_isMaxOn ⟨a1, htc ha1⟩ (hf.mono inter_subset_left)
    have hle : ∀ c' ∈ tA, f c' ≤ f a₀ := by
      intro c' hc'
      refine le_of_forall_pos_lt_add (fun ε hε => ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨a, ha, hfa⟩ := H n
      have := hmax (htc ha)
      have := hfa c' hc'
      simp only [mem_ofPred_eq] at *
      linarith
    have hall : ∀ c' ∈ A, f c' ≤ f a₀ := by
      intro c' hc'
      have hcont : ContinuousWithinAt f tA c' := (hf c' hc').mono htA
      have h1 := hcont.mem_closure_image (htA' hc')
      have h2 : f '' tA ⊆ Iic (f a₀) := by
        rintro _ ⟨y, hy, rfl⟩; exact hle y hy
      exact (isClosed_Iic.closure_subset_iff.mpr h2) h1
    exact le_trans ha₀.2 (le_amax hA ha₀.1 hall)
theorem ae_mem {Θ : Set ℝ} {q0 : Measure ℝ} (hq0 : q0 Θᶜ = 0) : ∀ᵐ θ ∂q0, θ ∈ Θ := by
  rw [ae_iff]; exact hq0
section dens
variable {X : Type*} [MeasurableSpace X]
theorem hmx {h : ℝ → X → ℝ≥0∞} (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (x : X) :
    Measurable (fun θ => h θ x) :=
  hh.comp (measurable_id.prodMk measurable_const)
theorem hmθ {h : ℝ → X → ℝ≥0∞} (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (θ : ℝ) :
    Measurable (h θ) :=
  hh.comp (measurable_const.prodMk measurable_id)
theorem lint_h {Θ : Set ℝ} (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) (h : ℝ → X → ℝ≥0∞) (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ))
    {θ : ℝ} (hθ : θ ∈ Θ) : ∫⁻ x, h θ x ∂ν = 1 := by
  have := (hprob θ hθ).measure_univ
  rw [hdens θ hθ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  exact this
def m (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) (x : X) : ℝ≥0∞ := ∫⁻ θ, h θ x ∂q0
theorem m_meas (q0 : Measure ℝ) [IsProbabilityMeasure q0] {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) : Measurable (m q0 h) :=
  hh.lintegral_prod_left'
theorem lint_prod {Θ : Set ℝ} (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) :
    ∫⁻ z, h z.1 z.2 ∂(q0.prod ν) = 1 := by
  rw [lintegral_prod _ hh.aemeasurable]
  have : ∀ᵐ θ ∂q0, ∫⁻ x, h θ x ∂ν = 1 := by
    filter_upwards [ae_mem hq0] with θ hθ using lint_h H hprob ν h hdens hθ
  rw [lintegral_congr_ae this]; simp
theorem lint_m {Θ : Set ℝ} (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) :
    ∫⁻ x, m q0 h x ∂ν = 1 := by
  unfold m
  rw [← lintegral_lintegral_swap hh.aemeasurable, ← lintegral_prod _ hh.aemeasurable]
  exact lint_prod q0 hq0 H hprob ν h hh hdens
def V {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) (x : X) (a : ℝ) : ℝ :=
  ∫ θ, ub D a θ * (h θ x).toReal ∂q0
theorem V_meas {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (a : ℝ) :
    Measurable (fun x => V D q0 h x a) := by
  have hf : Measurable (Function.uncurry (fun (θ : ℝ) (x : X) => ub D a θ * (h θ x).toReal)) :=
    ((ub_measurable hΘ D).comp (measurable_const.prodMk measurable_fst)).mul
      hh.ennreal_toReal
  exact (hf.stronglyMeasurable.integral_prod_left (μ := q0)).measurable
omit [MeasurableSpace X] in
theorem V_eq_u {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) (hq0 : q0 Θᶜ = 0)
    (h : ℝ → X → ℝ≥0∞) (x : X) {a : ℝ} (ha : a ∈ D.A) :
    V D q0 h x a = ∫ θ, D.u a θ * (h θ x).toReal ∂q0 := by
  unfold V
  refine integral_congr_ae ?_
  filter_upwards [ae_mem hq0] with θ hθ
  rw [ub_eq D ha hθ]
theorem V_zero {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) {x : X} (hx : m q0 h x = 0) (a : ℝ) :
    V D q0 h x a = 0 := by
  unfold m at hx
  rw [lintegral_eq_zero_iff (hmx hh x)] at hx
  unfold V
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hx] with θ hθ
  simp only [Pi.zero_apply] at hθ
  simp [hθ]
theorem V_cont {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) {x : X} (hx : m q0 h x ≠ ∞) :
    ContinuousOn (fun a => V D q0 h x a) D.A := by
  obtain ⟨M, -, hM⟩ := ub_bound hΘ D
  have hint : Integrable (fun θ => (h θ x).toReal) q0 :=
    integrable_toReal_of_lintegral_ne_top (hmx hh x).aemeasurable hx
  refine continuousOn_of_dominated (bound := fun θ => M * (h θ x).toReal) ?_ ?_
    (hint.const_mul M) ?_
  · intro a _
    exact (((ub_measurable hΘ D).comp (measurable_const.prodMk measurable_id)).mul
      (hmx hh x).ennreal_toReal).aestronglyMeasurable
  · intro a _
    refine Filter.Eventually.of_forall (fun θ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (hM a θ) ENNReal.toReal_nonneg
  · filter_upwards [ae_mem hq0] with θ hθ
    exact (ub_cont D hθ).mul continuousOn_const
theorem payoff_eq {Θ : Set ℝ} (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0]
    (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) (D : MonotoneDP Θ)
    (σ : X → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A) :
    Integrable (fun x => V D q0 h x (σ x)) ν ∧ payoff D q0 H σ = ∫ x, V D q0 h x (σ x) ∂ν := by
  obtain ⟨M, -, hM⟩ := ub_bound hΘ D
  set F : ℝ → X → ℝ := fun θ x => ub D (σ x) θ * (h θ x).toReal with hF
  have hFm : Measurable (Function.uncurry F) :=
    ((ub_measurable hΘ D).comp ((hσ.comp measurable_snd).prodMk measurable_fst)).mul
      hh.ennreal_toReal
  have hg : Integrable (fun z : ℝ × X => (h z.1 z.2).toReal) (q0.prod ν) :=
    integrable_toReal_of_lintegral_ne_top hh.aemeasurable
      (by rw [lint_prod q0 hq0 H hprob ν h hh hdens]; exact ENNReal.one_ne_top)
  have hFi : Integrable (Function.uncurry F) (q0.prod ν) := by
    refine (hg.const_mul M).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => ?_))
    simp only [Function.uncurry, hF]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (hM _ _) ENNReal.toReal_nonneg
  refine ⟨hFi.integral_prod_right, ?_⟩
  have h1 : ∀ᵐ θ ∂q0, ∫ x, D.u (σ x) θ ∂(H θ) = ∫ x, F θ x ∂ν := by
    filter_upwards [ae_mem hq0] with θ hθ
    rw [hdens θ hθ, integral_withDensity_eq_integral_toReal_smul (hmθ hh θ)
      (ae_lt_top (hmθ hh θ) (by rw [lint_h H hprob ν h hdens hθ]; exact ENNReal.one_ne_top))]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [hF, smul_eq_mul, ub_eq D (hσA x) hθ, mul_comm]
  unfold payoff
  rw [integral_congr_ae h1, integral_integral_swap hFi]
  rfl
def Nset (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) : Set X := {x | m q0 h x = 0 ∨ m q0 h x = ∞}
open Classical in
def W {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) (x : X) (a : ℝ) : ℝ :=
  if x ∈ Nset q0 h then 0 else V D q0 h x a
theorem Nset_meas (q0 : Measure ℝ) [IsProbabilityMeasure q0] {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) : MeasurableSet (Nset q0 h) := by
  have : Nset q0 h = m q0 h ⁻¹' {0, ∞} := by ext x; simp [Nset]
  rw [this]
  exact (m_meas q0 hh) ((measurableSet_singleton _).insert _)
omit [MeasurableSpace X] in
theorem W_eq {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ) (h : ℝ → X → ℝ≥0∞) {x : X}
    (hx : x ∉ Nset q0 h) : W D q0 h x = V D q0 h x := by
  funext a; simp [W, hx]
theorem W_cont {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (x : X) :
    ContinuousOn (W D q0 h x) D.A := by
  by_cases hx : x ∈ Nset q0 h
  · have : W D q0 h x = fun _ => 0 := by funext a; simp [W, hx]
    rw [this]; exact continuousOn_const
  · rw [W_eq D q0 h hx]
    exact V_cont hΘ D q0 hq0 hh (fun h' => hx (Or.inr h'))
theorem W_meas {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) (a : ℝ) :
    Measurable (fun x => W D q0 h x a) := by
  classical
  unfold W
  exact Measurable.ite (Nset_meas q0 hh) measurable_const (V_meas hΘ D q0 hh a)
theorem sig_meas {Θ : Set ℝ} (hΘ : IsCompact Θ) (D : MonotoneDP Θ) (q0 : Measure ℝ)
    [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0) {h : ℝ → X → ℝ≥0∞}
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2)) :
    Measurable (fun x => amax D.A (W D q0 h x)) := by
  refine measurable_of_Ici (fun c => ?_)
  obtain ⟨tA, htA, htAc, htA'⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace D.A).exists_countable_dense_subset
  obtain ⟨tc, htc, htcc, htc'⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (D.A ∩ Ici c)).exists_countable_dense_subset
  have : (fun x => amax D.A (W D q0 h x)) ⁻¹' Ici c =
      ⋂ n : ℕ, ⋃ a ∈ tc, ⋂ c' ∈ tA,
        {x | W D q0 h x c' ≤ W D q0 h x a + 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_preimage, mem_Ici, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact le_amax_iff (A_compact D) (A_nonempty D) (W_cont hΘ D q0 hq0 hh x) c htA htA' htc htc'
  rw [this]
  refine MeasurableSet.iInter (fun n => ?_)
  refine MeasurableSet.biUnion htcc (fun a _ => ?_)
  refine MeasurableSet.biInter htAc (fun c' _ => ?_)
  exact measurableSet_le (W_meas hΘ D q0 hh c') ((W_meas hΘ D q0 hh a).add_const _)
theorem m_ae_lt_top {Θ : Set ℝ} (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) : ∀ᵐ x ∂ν, m q0 h x < ∞ :=
  ae_lt_top (m_meas q0 hh) (by rw [lint_m q0 hq0 H hprob ν h hh hdens]; exact ENNReal.one_ne_top)
theorem Nset_null {Θ : Set ℝ} (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hH : Measurable H) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) : ∀ᵐ θ ∂q0, H θ (Nset q0 h) = 0 := by
  have hN := Nset_meas q0 hh
  have hmeas : Measurable (fun θ => H θ (Nset q0 h)) := (Measure.measurable_coe hN).comp hH
  have h1 : ∀ᵐ θ ∂q0, H θ (Nset q0 h) = ∫⁻ x, h θ x ∂(ν.restrict (Nset q0 h)) := by
    filter_upwards [ae_mem hq0] with θ hθ
    rw [hdens θ hθ, withDensity_apply _ hN]
  have h2 : ∫⁻ θ, H θ (Nset q0 h) ∂q0 = 0 := by
    rw [lintegral_congr_ae h1, lintegral_lintegral_swap hh.aemeasurable]
    change ∫⁻ x in Nset q0 h, m q0 h x ∂ν = 0
    rw [setLIntegral_congr_fun_ae (g := fun _ => 0) hN ?_]
    · simp
    filter_upwards [m_ae_lt_top q0 hq0 H hprob ν h hh hdens] with x hx hxN
    rcases hxN with h0 | hinf
    · exact h0
    · exact absurd hinf hx.ne
  have := (lintegral_eq_zero_iff hmeas).mp h2
  filter_upwards [this] with θ hθ
  exact hθ
end dens
end AEL.PL4
namespace AEL
open AuctionsExperiments
theorem bayes_density {X : Type*} [Lattice X] [MeasurableSpace X] {Θ : Set ℝ}
    (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0] (hq0 : q0 Θᶜ = 0)
    (H : ℝ → Measure X) (hH : Measurable H) (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (H θ))
    (ν : Measure X) [SigmaFinite ν] (h : ℝ → X → ℝ≥0∞)
    (hh : Measurable (fun z : ℝ × X => h z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H θ = ν.withDensity (h θ)) (haff : IsAffiliatedFamily Θ h)
    (D : MonotoneDP Θ) (σ : X → ℝ) (hσ : Measurable σ) (hσA : ∀ x, σ x ∈ D.A) :
    ∃ σ' : X → ℝ, Measurable σ' ∧ (∀ x, σ' x ∈ D.A) ∧
      ∃ N : Set X, MeasurableSet N ∧ (∀ᵐ θ ∂q0, H θ N = 0) ∧
        (∀ x z, z ≤ x → x ∉ N → z ∉ N → σ' z ≤ σ' x) ∧ payoff D q0 H σ ≤ payoff D q0 H σ' := by
  have hA := PL4.A_compact D
  have hAne := PL4.A_nonempty D
  have hspec := fun x => PL4.amax_spec hA hAne (PL4.W_cont hΘ D q0 hq0 hh x)
  refine ⟨fun x => PL4.amax D.A (PL4.W D q0 h x), PL4.sig_meas hΘ D q0 hq0 hh,
    fun x => (hspec x).1, PL4.Nset q0 h, PL4.Nset_meas q0 hh,
    PL4.Nset_null q0 hq0 H hH hprob ν h hh hdens, ?_, ?_⟩
  · intro x z hzx hx hz
    by_contra hlt
    rw [not_le] at hlt
    have hWx := PL4.W_eq D q0 h hx
    have hWz := PL4.W_eq D q0 h hz
    have hx' : PL4.m q0 h x ≠ ∞ := fun h' => hx (Or.inr h')
    have hz' : PL4.m q0 h z ≠ ∞ := fun h' => hz (Or.inr h')
    have hz0 : PL4.m q0 h z ≠ 0 := fun h' => hz (Or.inl h')
    set a := PL4.amax D.A (PL4.W D q0 h z) with ha_def
    set b := PL4.amax D.A (PL4.W D q0 h x) with hb_def
    have ha : a ∈ D.A := (hspec z).1
    have hb : b ∈ D.A := (hspec x).1
    have hMLR : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ →
        (fun θ => h θ x) θ' * (fun θ => h θ z) θ ≤ (fun θ => h θ x) θ * (fun θ => h θ z) θ' := by
      intro θ hθ θ' hθ' hlt'
      have := haff θ hθ θ' hθ' hlt' z x
      rw [inf_eq_left.mpr hzx, sup_eq_right.mpr hzx] at this
      simp only
      calc h θ' x * h θ z = h θ z * h θ' x := mul_comm _ _
        _ ≤ h θ' z * h θ x := this
        _ = h θ x * h θ' z := mul_comm _ _
    have hopt : ∀ c ∈ D.A, b ≤ c → c ≤ a →
        ∫ θ, D.u c θ * ((fun θ => h θ z) θ).toReal ∂q0 ≤
          ∫ θ, D.u a θ * ((fun θ => h θ z) θ).toReal ∂q0 := by
      intro c hc _ _
      simp only
      rw [← PL4.V_eq_u D q0 hq0 h z hc, ← PL4.V_eq_u D q0 hq0 h z ha, ← hWz]
      exact (hspec z).2 c hc
    have key := argmax_shift hΘ q0 hq0 D (fun θ => h θ x) (fun θ => h θ z) (PL4.hmx hh x)
      (PL4.hmx hh z) hx' hz' hMLR hz0 ha hb hlt hopt
    rw [← PL4.V_eq_u D q0 hq0 h x hb, ← PL4.V_eq_u D q0 hq0 h x ha, ← hWx] at key
    have hle : a ≤ b := by
      refine PL4.le_amax hA ha (fun c hc => le_trans ?_ key)
      exact (hspec x).2 c hc
    exact absurd hlt (not_lt.mpr hle)
  · obtain ⟨hi1, he1⟩ := PL4.payoff_eq hΘ q0 hq0 H hprob ν h hh hdens D σ hσ hσA
    obtain ⟨hi2, he2⟩ := PL4.payoff_eq hΘ q0 hq0 H hprob ν h hh hdens D _
      (PL4.sig_meas hΘ D q0 hq0 hh) (fun x => (hspec x).1)
    rw [he1, he2]
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [PL4.m_ae_lt_top q0 hq0 H hprob ν h hh hdens] with x hxt
    by_cases hx : x ∈ PL4.Nset q0 h
    · have h0 : PL4.m q0 h x = 0 := by
        rcases hx with h0 | hinf
        · exact h0
        · exact absurd hinf hxt.ne
      simp only [PL4.V_zero D q0 hh h0, le_refl]
    · have := (hspec x).2 (σ x) (hσA x)
      rw [PL4.W_eq D q0 h hx] at this ⊢
      exact this
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL
open AuctionsExperiments
theorem theorem_B_1_main {X₁ X₂ : Type*} [Lattice X₁] [Lattice X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] (Θ : Set ℝ) (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0]
    (hq0 : q0 Θᶜ = 0) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hH₁ : Measurable H₁) (hH₂ : Measurable H₂)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ)) (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (ν₂ : Measure X₂) [SigmaFinite ν₂] (h₂ : ℝ → X₂ → ℝ≥0∞)
    (hh₂ : Measurable (fun z : ℝ × X₂ => h₂ z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H₂ θ = ν₂.withDensity (h₂ θ))
    (φ : ℝ → X₂ → X₁) (hφ : IsMonotoneFamily Θ H₂ φ)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (haff : IsAffiliatedFamily Θ h₂) (D : MonotoneDP Θ) :
    valueOfInfo D q0 H₂ ≤ valueOfInfo D q0 H₁ := by
  refine valueOfInfo_le_of_approx hΘ q0 hq0 D H₁ H₂ hprob₁ ?_
  intro σ₂ hσ₂ hσ₂A ε hε
  obtain ⟨σ', hσ', hσ'A, N, hN, hNae, hmono, hpay⟩ :=
    bayes_density hΘ q0 hq0 H₂ hH₂ hprob₂ ν₂ h₂ hh₂ hdens haff D σ₂ hσ₂ hσ₂A
  obtain ⟨σ₁, hσ₁, hσ₁A, hcmp⟩ := transport hΘ H₁ H₂ hprob₁ hprob₂ φ hφ.1 hφ.2.1 hφ.2.2.1 hrel
    D σ' hσ' hσ'A N hN hmono
    (fun θ hθ a => hφ.2.2.2 θ hθ _ ((measurableSet_le measurable_const hσ').diff hN))
  refine ⟨σ₁, hσ₁, hσ₁A, ?_⟩
  have h2 : payoff D q0 H₂ σ' ≤ payoff D q0 H₁ σ₁ :=
    payoff_le_of_ae hΘ q0 hq0 D H₁ H₂ ⟨H₁, hH₁, fun _ _ => rfl⟩ ⟨H₂, hH₂, fun _ _ => rfl⟩
      hprob₁ hprob₂ σ₁ hσ₁ hσ₁A σ' hσ' hσ'A (by
        filter_upwards [hNae, (mem_ae_iff.mpr hq0 : ∀ᵐ θ ∂q0, θ ∈ Θ)] with θ hθN hθ
        exact hcmp θ hθ hθN)
  linarith
end AEL
open AuctionsExperiments
theorem solution {X₁ X₂ : Type*} [Lattice X₁] [Lattice X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] (Θ : Set ℝ) (hΘ : IsCompact Θ) (q0 : Measure ℝ) [IsProbabilityMeasure q0]
    (hq0 : q0 Θᶜ = 0) (H₁ : ℝ → Measure X₁) (H₂ : ℝ → Measure X₂)
    (hH₁ : Measurable H₁) (hH₂ : Measurable H₂)
    (hprob₁ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₁ θ)) (hprob₂ : ∀ θ ∈ Θ, IsProbabilityMeasure (H₂ θ))
    (ν₂ : Measure X₂) [SigmaFinite ν₂] (h₂ : ℝ → X₂ → ℝ≥0∞)
    (hh₂ : Measurable (fun z : ℝ × X₂ => h₂ z.1 z.2))
    (hdens : ∀ θ ∈ Θ, H₂ θ = ν₂.withDensity (h₂ θ))
    (φ : ℝ → X₂ → X₁) (hφ : IsMonotoneFamily Θ H₂ φ)
    (hrel : ∀ θ ∈ Θ, ∀ E : Set X₁, MeasurableSet E → H₁ θ E = H₂ θ (φ θ ⁻¹' E))
    (haff : IsAffiliatedFamily Θ h₂) (D : MonotoneDP Θ) :
    valueOfInfo D q0 H₂ ≤ valueOfInfo D q0 H₁ :=
  AEL.theorem_B_1_main Θ hΘ q0 hq0 H₁ H₂ hH₁ hH₂ hprob₁ hprob₂ ν₂ h₂ hh₂ hdens φ hφ hrel haff D
