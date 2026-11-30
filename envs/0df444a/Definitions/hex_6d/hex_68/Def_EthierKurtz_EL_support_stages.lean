-- Prove2me | Definitions.hex_6d.hex_68.Def_EthierKurtz_EL_support_stages
-- name    : EthierKurtz_EL_support_stages
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:12.234033+00:00
-- url     : https://prove2.me/theorems/6d6836ca-6012-4067-9981-135ba4f22457
-- title:
--   Support library for localization: the recursive restart construction
-- statement:
--   Support library for the localization theorem (Ethier–Kurtz, Chapter 4, Theorem 6.3): the recursive restart construction on the product space $\Omega=[0,1]^{\mathbb N}$ with the product of Lebesgue measures.
--
--   1. **Stopped martingale problem.** `SolvesUpTo a b μ P X τ` says that $X$ solves the martingale problem for $(a,b,\mu)$ up to the rational random time $\tau$: the increments $f(X_{t\wedge\tau})-f(X_{s\wedge\tau})-\int_{s\wedge\tau}^{t\wedge\tau}G_uf(X_u)\,du$ are orthogonal to bounded continuous functionals of the past.
--   2. **Stages.** Stage $j$ is a pair $(X^{(j)},\tau_j)$. Stage $j+1$ keeps $X^{(j)}$ up to $\tau_j$, then continues with a solution of a localized problem started at $X^{(j)}_{\tau_j}$, driven by coordinate $j+1$ of $\Omega$. It stops at the next exit time of a small ball, or one time unit later.
--   3. **Step lemma.** If stage $j$ solves the stopped martingale problem, so does stage $j+1$. The proof integrates out the fresh coordinate, using independence of the coordinates.
--
--   **Formalization Note.** This file is a support library containing lemmas as well as definitions, because the full development exceeds the size limit for a single proof file.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 4, Section 6, Theorem 6.3 (existence by localization) and Chapter 5, Section 3 (Lyapunov non-explosion); Stroock–Varadhan, Multidimensional Diffusion Processes (1979), Chapter 10.

import Definitions.hex_0a.hex_07.Def_EthierKurtz_EL_support_C1LOC
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def SolvesUpTo {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (E d)) (P : Measure Ω) (X : ℝ≥0 → Ω → E d) (τ : Ω → ℚ≥0) : Prop :=
  Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2) ∧ Measurable τ ∧ P.map (X 0) = μ ∧
  ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ s t : ℝ≥0, s ≤ t → ∀ (n : ℕ) (rr : Fin n → ℝ≥0), (∀ i, rr i ≤ s) →
      ∀ h : Fin n → (E d) →ᵇ ℝ,
        ∫ w, mpInc a b f X (min s ((τ w : ℚ≥0) : ℝ≥0)) (min t ((τ w : ℚ≥0) : ℝ≥0)) w *
          ∏ i, h i (X (rr i) w) ∂P = 0
end EthierKurtz.EL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology unitInterval
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
abbrev Om : Type := ℕ → I
noncomputable def Pinf : Measure Om := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
instance : IsProbabilityMeasure Pinf := by unfold Pinf; infer_instance
def trunc (j : ℕ) (om : Om) : Om := fun i => if i ≤ j then om i else 0
lemma measurable_trunc (j : ℕ) : Measurable (trunc j) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i ≤ j
  · simp only [trunc, hi, if_true]; exact measurable_pi_apply i
  · simp only [trunc, hi, if_false]; exact measurable_const
lemma trunc_apply_of_le {j i : ℕ} (h : i ≤ j) (om : Om) : trunc j om i = om i := by
  simp [trunc, h]
lemma trunc_trunc_of_le {j k : ℕ} (h : j ≤ k) (om : Om) : trunc j (trunc k om) = trunc j om := by
  funext i
  by_cases hi : i ≤ j
  · simp [trunc, hi, hi.trans h]
  · simp [trunc, hi]
def DepOn {β : Type*} (j : ℕ) (f : Om → β) : Prop := ∀ om, f (trunc j om) = f om
lemma DepOn.mono {β : Type*} {j k : ℕ} {f : Om → β} (h : DepOn j f) (hjk : j ≤ k) :
    DepOn k f := by
  intro om
  rw [← h (trunc k om), trunc_trunc_of_le hjk, h]
lemma DepOn.congr {β : Type*} {j : ℕ} {f : Om → β} (h : DepOn j f) {om om' : Om}
    (hom : ∀ i ≤ j, om i = om' i) : f om = f om' := by
  rw [← h om, ← h om']
  congr 1
  funext i
  by_cases hi : i ≤ j <;> simp [trunc, hi, hom i]
lemma map_trunc_eval (j : ℕ) :
    Pinf.map (fun om => (trunc j om, om (j + 1))) = (Pinf.map (trunc j)).prod volume := by
  have hind : iIndepFun (fun i (om : Om) => om i) Pinf := by
    unfold Pinf
    exact iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
      (X := fun _ (x : I) => x) (fun _ => measurable_id)
  have hST : Disjoint (Finset.range (j + 1)) ({j + 1} : Finset ℕ) := by
    simp
  have h2 := hind.indepFun_finset (Finset.range (j + 1)) {j + 1} hST (fun i => measurable_pi_apply i)
  let φ : ((i : Finset.range (j + 1)) → I) → Om := fun r i =>
    if h : i < j + 1 then r ⟨i, Finset.mem_range.2 h⟩ else 0
  have hφ : Measurable φ := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i < j + 1
    · simp only [φ, h, dif_pos]; exact measurable_pi_apply _
    · simp only [φ, h, dif_neg, not_false_eq_true]; exact measurable_const
  let ψ : ((i : ({j + 1} : Finset ℕ)) → I) → I := fun r => r ⟨j + 1, Finset.mem_singleton_self _⟩
  have hψ : Measurable ψ := measurable_pi_apply _
  have h3 := h2.comp hφ hψ
  have e1 : (φ ∘ fun a (i : Finset.range (j + 1)) => a (i : ℕ)) = trunc j := by
    funext om i
    simp only [Function.comp, φ, trunc]
    by_cases h : i < j + 1
    · simp [h, Nat.lt_succ_iff.1 h]
    · simp [h, show ¬ i ≤ j by omega]
  have e2 : (ψ ∘ fun (a : Om) (i : ({j + 1} : Finset ℕ)) => a (i : ℕ)) =
      fun (om : Om) => om (j + 1) := rfl
  rw [e1, e2] at h3
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_trunc j).aemeasurable
    (measurable_pi_apply (j + 1)).aemeasurable).1 h3]
  congr 1
  unfold Pinf
  exact Measure.infinitePi_map_eval _ (j + 1)
lemma lintegral_next (j : ℕ) {F : Om × I → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ om u, F (trunc j om, u) = F (om, u)) :
    ∫⁻ om, F (om, om (j + 1)) ∂Pinf = ∫⁻ om, ∫⁻ u, F (om, u) ∂volume ∂Pinf := by
  have hm : Measurable (fun om : Om => (trunc j om, om (j + 1))) :=
    (measurable_trunc j).prodMk (measurable_pi_apply _)
  calc ∫⁻ om, F (om, om (j + 1)) ∂Pinf = ∫⁻ om, F (trunc j om, om (j + 1)) ∂Pinf := by
        congr 1; funext om; rw [hdep]
    _ = ∫⁻ p, F p ∂(Pinf.map (fun om => (trunc j om, om (j + 1)))) := by
        rw [lintegral_map hF hm]
    _ = ∫⁻ r, ∫⁻ u, F (r, u) ∂volume ∂(Pinf.map (trunc j)) := by
        rw [map_trunc_eval, lintegral_prod _ hF.aemeasurable]
    _ = ∫⁻ om, ∫⁻ u, F (trunc j om, u) ∂volume ∂Pinf := by
        rw [lintegral_map (hF.lintegral_prod_right') (measurable_trunc j)]
    _ = ∫⁻ om, ∫⁻ u, F (om, u) ∂volume ∂Pinf := by
        congr 1; funext om; congr 1; funext u; rw [hdep]
lemma integral_next (j : ℕ) {F : Om × I → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) (hdep : ∀ om u, F (trunc j om, u) = F (om, u)) :
    ∫ om, F (om, om (j + 1)) ∂Pinf = ∫ om, ∫ u, F (om, u) ∂volume ∂Pinf := by
  have hm : Measurable (fun om : Om => (trunc j om, om (j + 1))) :=
    (measurable_trunc j).prodMk (measurable_pi_apply _)
  have hint : Integrable F ((Pinf.map (trunc j)).prod volume) :=
    integrable_of_bound hF.aestronglyMeasurable hC
  calc ∫ om, F (om, om (j + 1)) ∂Pinf = ∫ om, F (trunc j om, om (j + 1)) ∂Pinf := by
        congr 1; funext om; rw [hdep]
    _ = ∫ p, F p ∂(Pinf.map (fun om => (trunc j om, om (j + 1)))) := by
        rw [integral_map hm.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ r, ∫ u, F (r, u) ∂volume ∂(Pinf.map (trunc j)) := by
        rw [map_trunc_eval, integral_prod _ hint]
    _ = ∫ om, ∫ u, F (trunc j om, u) ∂volume ∂Pinf := by
        rw [integral_map (measurable_trunc j).aemeasurable
          (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable]
    _ = ∫ om, ∫ u, F (om, u) ∂volume ∂Pinf := by
        congr 1; funext om; congr 1; funext u; rw [hdep]
section rlawG
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [MeasurableSpace L]
  [MeasurableSingletonClass L]
noncomputable def rlawG (P : Measure Ω) (Y : Ω → E d) (lab : Ω → L) (ℓ : L) : Measure (E d) :=
  if P {w | lab w = ℓ} = 0 then Measure.dirac 0
  else (P {w | lab w = ℓ})⁻¹ • (P.restrict {w | lab w = ℓ}).map Y
lemma rlawG_prob (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → E d} (hY : Measurable Y)
    {lab : Ω → L} (hlab : Measurable lab) (ℓ : L) : IsProbabilityMeasure (rlawG P Y lab ℓ) := by
  unfold rlawG
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)
lemma ae_of_ae_rlawG (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → E d} (hY : Measurable Y)
    {lab : Ω → L} (hlab : Measurable lab) {ℓ : L} {p : (E d) → Prop}
    (h : ∀ᵐ x ∂(rlawG P Y lab ℓ), p x) : ∀ᵐ w ∂P, lab w = ℓ → p (Y w) := by
  have hS : MeasurableSet {w | lab w = ℓ} := hlab (measurableSet_singleton ℓ)
  unfold rlawG at h
  split_ifs at h with h0
  · rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) h0
    simp only [Set.mem_setOf_eq, _root_.not_imp] at hw
    exact hw.1
  · have h1 : (P {w | lab w = ℓ})⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    rw [Measure.ae_ennreal_smul_measure_iff h1] at h
    exact (ae_restrict_iff' hS).1 (ae_of_ae_map hY.aemeasurable h)
lemma rlawG_ae_of_forall (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → E d} (hY : Measurable Y)
    {lab : Ω → L} (hlab : Measurable lab) {ℓ : L} {S : Set (E d)} (hSm : MeasurableSet S)
    (h0 : P {w | lab w = ℓ} ≠ 0) (h : ∀ w, lab w = ℓ → Y w ∈ S) :
    ∀ᵐ x ∂(rlawG P Y lab ℓ), x ∈ S := by
  have hS : MeasurableSet {w | lab w = ℓ} := hlab (measurableSet_singleton ℓ)
  unfold rlawG
  rw [if_neg h0, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))]
  rw [ae_map_iff hY.aemeasurable (by exact hSm), ae_restrict_iff' hS]
  exact ae_of_all _ h
end rlawG
end EthierKurtz.EL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
attribute [local instance] Classical.propDecidable
noncomputable def sp (p : (E d) × (ℚ≥0 → E d)) : ℚ≥0 → E d :=
  fun q => p.1 + (ext p.2 q - ext p.2 0)
lemma measurable_sp : Measurable (sp (d := d)) :=
  measurable_pi_lambda _ fun q => measurable_fst.add
    (((measurable_ext_apply (q : ℝ≥0)).comp measurable_snd).sub
      ((measurable_ext_apply 0).comp measurable_snd))
lemma sp_of_continuous {Z : ℝ≥0 → E d} (hZ : Continuous Z) :
    sp (Z 0, fun q : ℚ≥0 => Z q) = fun q : ℚ≥0 => Z q := by
  funext q
  simp only [sp]
  rw [ext_of_continuous hZ]
  abel
lemma min_max_tsub (s v sg : ℝ≥0) : min (max s v) (v + sg) - v = min (s - v) sg := by
  rcases le_total s v with h | h
  · rw [max_eq_right h, min_eq_left (le_self_add), tsub_self, tsub_eq_zero_of_le h, zero_min]
  · rw [max_eq_left h]
    rcases le_total s (v + sg) with h2 | h2
    · rw [min_eq_left h2, min_eq_left]
      exact tsub_le_iff_left.2 h2
    · rw [min_eq_right h2, add_tsub_cancel_left, min_eq_right]
      exact le_tsub_of_add_le_left h2
lemma inball_real' {x0 : E d} {r : ℝ} (hr : 0 ≤ r) {K : ℚ≥0} {m : ℕ → ℕ} {Y : ℝ≥0 → E d}
    (hY : Continuous Y) (h : ∃ i, good x0 r K m i (fun q => Y q)) {u : ℝ≥0}
    (hu : u ≤ rule x0 r K m (fun q => Y q)) : dist (Y u) x0 ≤ r / 2 := by
  have hlim : Tendsto (fun n => Y ((qs u n : ℚ≥0) : ℝ≥0)) atTop (𝓝 (Y u)) :=
    (hY.tendsto u).comp (qs_tendsto u)
  refine le_of_tendsto (hlim.dist tendsto_const_nhds) (Eventually.of_forall fun n => ?_)
  apply rule_inball x0 K m hr h
  have : ((qs u n : ℚ≥0) : ℝ≥0) ≤ ((rule x0 r K m (fun q => Y q) : ℚ≥0) : ℝ≥0) :=
    (qs_le u n).trans hu
  exact_mod_cast this
lemma cont_stop_zero
    {a a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Measurable a) (hb : Measurable b) (ha' : Measurable a') (hb' : Measurable b')
    (hgb : GB a b) (v : ℚ≥0)
    (hgbv : GB (fun z => a' ((v : ℝ≥0) + z.1, z.2)) (fun z => b' ((v : ℝ≥0) + z.1, z.2)))
    {ν : Measure (E d)} [IsProbabilityMeasure ν] {κ : Kernel (E d) (ℚ≥0 → E d)}
    (hκ : GK a' b' v ν κ)
    (c : E d) {r : ℝ} (hr : 0 < r) (K : ℚ≥0) (m : ℕ → ℕ)
    (hagree : ∀ u : ℝ≥0, u ≤ (v : ℝ≥0) + (K : ℝ≥0) → ∀ x, dist x c < r →
      a' (u, x) = a (u, x) ∧ b' (u, x) = b (u, x))
    (hsucc : ∀ᵐ p ∂(ν ⊗ₘ κ), ∃ i, good c r K m i (sp p))
    {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (rr : Fin n → ℝ≥0)
    (hrr : ∀ i, rr i ≤ s) (h : Fin n → (E d) →ᵇ ℝ) :
    ∀ᵐ x ∂ν, ∫ ζ, mpInc a b f (fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u)
        (min (max s v) (((v + rule c r K m (sp (x, ζ)) : ℚ≥0)) : ℝ≥0))
        (min (max t v) (((v + rule c r K m (sp (x, ζ)) : ℚ≥0)) : ℝ≥0)) (x, ζ) *
        ∏ i, (if (v : ℝ≥0) < rr i then h i (Wc v x ζ (rr i)) else 1) ∂(κ x) = 0 := by
  obtain ⟨hκM, Ω', m', P', hP', Z, hZc, hZ, hjoint⟩ := hκ
  let _ := m'
  set sg := rule (d := d) c r K m with hsgdef
  have hsgm : Measurable sg := measurable_rule c K m hr.le
  have hsgR : IsRule sg := rule_isRule c K m hr.le
  set Y : ℝ≥0 → (E d) × (ℚ≥0 → E d) → E d := fun u p => Wc v p.1 p.2 u with hY
  have hYm : Measurable (fun z : ℝ≥0 × ((E d) × (ℚ≥0 → E d)) => Y z.1 z.2) := measurable_Wc v
  have hcast : Measurable (fun q : ℚ≥0 => (q : ℝ≥0)) := measurable_of_countable _
  set T : (E d) × (ℚ≥0 → E d) → ℝ≥0 := fun p => (((v + sg (sp p) : ℚ≥0)) : ℝ≥0) with hT
  have hTm : Measurable T :=
    hcast.comp (measurable_const.add (hsgm.comp measurable_sp))
  set Φ : (E d) × (ℚ≥0 → E d) → ℝ := fun p =>
    mpInc a b f Y (min (max s v) (T p)) (min (max t v) (T p)) p *
      ∏ i, (if (v : ℝ≥0) < rr i then h i (Y (rr i) p) else 1) with hΦ
  have hΦm : Measurable Φ :=
    (measurable_mpInc_var hgb ha hb hYm hf hfc (measurable_const.min hTm)
      (measurable_const.min hTm)).mul
      (measurable_prod_ite h _ fun i => measurable_eval' hYm _)
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := (E d) × (ℚ≥0 → E d)) hgb hf hfc (max t v)
  set B := C * ∏ i, max ‖h i‖ 1 with hB
  have hB0 : 0 ≤ B := mul_nonneg hC0 (Finset.prod_nonneg fun _ _ => by positivity)
  have hΦb : ∀ p, |Φ p| ≤ B := by
    intro p
    simp only [hΦ, abs_mul]
    exact mul_le_mul (hC Y _ _ (min_le_min_right _ (max_le_max_right _ hst))
      ((min_le_left _ _)) p) (abs_prod_ite_le h _ _) (abs_nonneg _) hC0
  set φ : (E d) → ℝ := fun x => ∫ ζ, Φ (x, ζ) ∂(κ x) with hφ
  have hφm : Measurable φ :=
    (hΦm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hφb : ∀ x, |φ x| ≤ B := by
    intro x
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun ζ => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hΦb _
    · simp
  have hZ0m : Measurable (Z 0) := measurable_eval' hZ.1 0
  have hRPm : Measurable (RP Z) := measurable_RP hZ.1
  have hsuccZ : ∀ᵐ w ∂P', ∃ i, good c r K m i (RP Z w) := by
    have h1 : ∀ᵐ p ∂(P'.map (fun w => (Z 0 w, RP Z w))), ∃ i, good c r K m i (sp p) := by
      rw [← hjoint]; exact hsucc
    have h2 := ae_of_ae_map (hZ0m.prodMk hRPm).aemeasurable h1
    filter_upwards [h2] with w hw
    have e : sp (Z 0 w, RP Z w) = RP Z w := sp_of_continuous (hZc w)
    rwa [e] at hw
  set a₁ : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d) := fun z => a ((v : ℝ≥0) + z.1, z.2) with ha₁
  set b₁ : ℝ≥0 × (E d) → (E d) := fun z => b ((v : ℝ≥0) + z.1, z.2) with hb₁
  set a₂ : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d) := fun z => a' ((v : ℝ≥0) + z.1, z.2) with ha₂
  set b₂ : ℝ≥0 × (E d) → (E d) := fun z => b' ((v : ℝ≥0) + z.1, z.2) with hb₂
  have ha₂m : Measurable a₂ := ha'.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hb₂m : Measurable b₂ := hb'.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hzero : φ =ᵐ[ν] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun S _ _ =>
      (integrable_of_bound hφm.aestronglyMeasurable hφb).integrableOn) fun S hS _ => ?_
    have hInd : Measurable (fun x : E d => S.indicator (1 : (E d) → ℝ) x) :=
      measurable_const.indicator hS
    have hint : Integrable (fun p : (E d) × (ℚ≥0 → E d) => S.indicator 1 p.1 * Φ p) (ν ⊗ₘ κ) := by
      refine integrable_of_bound ((hInd.comp measurable_fst).mul hΦm).aestronglyMeasurable
        (C := 1 * B) fun p => ?_
      rw [abs_mul]
      refine mul_le_mul ?_ (hΦb p) (abs_nonneg _) zero_le_one
      by_cases hp : p.1 ∈ S <;> simp [Set.indicator, hp]
    set G : Ω' → ℝ := fun w => S.indicator 1 (Z 0 w) *
      ∏ i, (if (v : ℝ≥0) < rr i then h i (Z (rr i - v) w) else 1) with hG
    calc ∫ x in S, φ x ∂ν = ∫ x, S.indicator 1 x * φ x ∂ν := by
          rw [← integral_indicator hS]; congr 1; funext x
          by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
      _ = ∫ x, ∫ ζ, S.indicator 1 (x, ζ).1 * Φ (x, ζ) ∂(κ x) ∂ν := by
          congr 1; funext x; simp only [hφ]; rw [integral_const_mul]
      _ = ∫ p, S.indicator 1 p.1 * Φ p ∂(ν ⊗ₘ κ) := (Measure.integral_compProd hint).symm
      _ = ∫ w, S.indicator 1 (Z 0 w) * Φ (Z 0 w, RP Z w) ∂P' := by
          have hm2 : Measurable (fun p : (E d) × (ℚ≥0 → E d) => S.indicator 1 p.1 * Φ p) :=
            (hInd.comp measurable_fst).mul hΦm
          rw [hjoint, integral_map (hZ0m.prodMk hRPm).aemeasurable hm2.aestronglyMeasurable]
      _ = ∫ w, G w * mpInc a₂ b₂ f Z (min (s - v) ((sg (RP Z w) : ℚ≥0) : ℝ≥0))
            (min (t - v) ((sg (RP Z w) : ℚ≥0) : ℝ≥0)) w ∂P' := by
          refine integral_congr_ae ?_
          filter_upwards [hsuccZ] with w hw
          have hYZ : ∀ u, Y u (Z 0 w, RP Z w) = Z (u - v) w := fun u =>
            Wc_of_continuous (hZc w) u
          have hsp : sp (Z 0 w, RP Z w) = RP Z w := sp_of_continuous (hZc w)
          have hTw : T (Z 0 w, RP Z w) = (v : ℝ≥0) + ((sg (RP Z w) : ℚ≥0) : ℝ≥0) := by
            simp only [hT, hsp, NNRat.cast_add]
          set sgw : ℝ≥0 := ((sg (RP Z w) : ℚ≥0) : ℝ≥0) with hsgw
          have hvα : (v : ℝ≥0) ≤ min (max s v) ((v : ℝ≥0) + sgw) :=
            le_min (le_max_right _ _) le_self_add
          have hαβ : min (max s v) ((v : ℝ≥0) + sgw) ≤ min (max t v) ((v : ℝ≥0) + sgw) :=
            min_le_min_right _ (max_le_max_right _ hst)
          have e1 : mpInc a b f Y (min (max s v) (T (Z 0 w, RP Z w)))
              (min (max t v) (T (Z 0 w, RP Z w))) (Z 0 w, RP Z w) =
              mpInc a b f (fun u w => Z (u - v) w) (min (max s v) ((v : ℝ≥0) + sgw))
                (min (max t v) ((v : ℝ≥0) + sgw)) w := by
            rw [hTw]
            exact mpInc_congr hαβ (fun u _ _ => hYZ u) (fun _ _ _ => ⟨rfl, rfl⟩)
          rw [mpInc_shift a b f Z v hvα hαβ, min_max_tsub, min_max_tsub] at e1
          have e2 : mpInc a₁ b₁ f Z (min (s - v) sgw) (min (t - v) sgw) w =
              mpInc a₂ b₂ f Z (min (s - v) sgw) (min (t - v) sgw) w := by
            refine mpInc_congr (min_le_min_right _ (tsub_le_tsub_right hst _))
              (fun u _ _ => rfl) fun u _ hu => ?_
            have husg : u ≤ sgw := hu.trans (min_le_right _ _)
            have hd : dist (Z u w) c ≤ r / 2 := by
              refine inball_real' hr.le (hZc w) hw ?_
              exact husg
            have hd' : dist (Z u w) c < r := by linarith
            have hK : (v : ℝ≥0) + u ≤ (v : ℝ≥0) + (K : ℝ≥0) := by
              refine add_le_add le_rfl (husg.trans ?_)
              rw [hsgw]
              exact_mod_cast rule_le c r K m (RP Z w)
            obtain ⟨e3, e4⟩ := hagree _ hK _ hd'
            exact ⟨e3.symm, e4.symm⟩
          simp only [hΦ, hG, e1, hYZ]
          erw [e2]
          ring
      _ = 0 := by
          refine optional_stopping ha₂m hb₂m hgbv hZ hf hfc (tsub_le_tsub_right hst _) ?_
            (K := 1 * ∏ i, max ‖h i‖ 1) (fun w => ?_) (fun w => sg (RP Z w))
            (fun q => hsgR.measurableSet_Fil hsgm Z q)
          · refine Measurable.stronglyMeasurable ?_
            letI : MeasurableSpace Ω' := Fil Z (s - v)
            refine Measurable.mul ?_ (measurable_prod_ite h _ fun i => ?_)
            · refine hInd.comp ?_
              intro A hA
              exact measurableSet_Fil Z bot_le hA
            · intro A hA
              exact measurableSet_Fil Z (tsub_le_tsub_right (hrr i) _) hA
          · simp only [hG]
            rw [abs_mul]
            refine mul_le_mul ?_ (abs_prod_ite_le h _ _) (abs_nonneg _) zero_le_one
            by_cases hp : Z 0 w ∈ S <;> simp [Set.indicator, hp]
  filter_upwards [hzero] with x hx
  exact hx
end EthierKurtz.EL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction unitInterval
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
attribute [local instance] Classical.propDecidable
def OscE (N : ℚ≥0) (m : ℕ) (δ : ℝ) : Set (ℚ≥0 → E d) :=
  ⋃ q1 : ℚ≥0, ⋃ q2 : ℚ≥0, ⋃ (_ : q1 < q2 ∧ q2 ≤ N ∧ (q2 : ℚ) - q1 ≤ 1 / ((m : ℚ) + 1)),
    {π | δ < dist (π q2) (π q1)}
lemma measurableSet_OscE (N : ℚ≥0) (m : ℕ) (δ : ℝ) : MeasurableSet (OscE (d := d) N m δ) :=
  MeasurableSet.iUnion fun q1 => MeasurableSet.iUnion fun q2 => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply q2).dist (measurable_pi_apply q1))
lemma OscE_anti (N : ℚ≥0) (δ : ℝ) : Antitone (fun m => OscE (d := d) N m δ) := by
  intro m m' hmm π hπ
  simp only [OscE, mem_iUnion] at hπ ⊢
  obtain ⟨q1, q2, ⟨h1, h2, h3⟩, h4⟩ := hπ
  refine ⟨q1, q2, ⟨h1, h2, h3.trans ?_⟩, h4⟩
  gcongr
lemma not_mem_OscE_of_continuous {Y : ℝ≥0 → E d} (hY : Continuous Y) (N : ℚ≥0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ m, (fun q : ℚ≥0 => Y q) ∉ OscE N m δ := by
  have hU : UniformContinuousOn Y (Icc 0 (N : ℝ≥0)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hY.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hU
  obtain ⟨η, hη, hU⟩ := hU δ hδ
  obtain ⟨k, hk⟩ := exists_k η hη
  refine ⟨k, fun hπ => ?_⟩
  simp only [OscE, mem_iUnion] at hπ
  obtain ⟨q1, q2, ⟨h1, h2, h3⟩, h4⟩ := hπ
  have hq2 : ((q2 : ℝ≥0)) ∈ Icc 0 (N : ℝ≥0) := ⟨bot_le, by exact_mod_cast h2⟩
  have hq1 : ((q1 : ℝ≥0)) ∈ Icc 0 (N : ℝ≥0) := ⟨bot_le, by exact_mod_cast (h1.le.trans h2)⟩
  have hd : dist (q2 : ℝ≥0) (q1 : ℝ≥0) < η := by
    rw [NNReal.dist_eq]
    have e1 : (((q2 : ℝ≥0)) : ℝ) = ((q2 : ℚ) : ℝ) := rfl
    have e2 : (((q1 : ℝ≥0)) : ℝ) = ((q1 : ℚ) : ℝ) := rfl
    rw [e1, e2]
    have h12 : ((q1 : ℚ) : ℝ) ≤ ((q2 : ℚ) : ℝ) := by exact_mod_cast h1.le
    rw [abs_of_nonneg (by linarith)]
    have h3' : ((q2 : ℚ) : ℝ) - ((q1 : ℚ) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      exact this
    linarith
  have := hU _ hq2 _ hq1 hd
  have h4' : δ < dist (Y q2) (Y q1) := h4
  linarith
lemma exists_m_single {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {Z : ℝ≥0 → Ω → E d} (hZm : Measurable (RP Z)) (hZc : ∀ w, Continuous (fun t => Z t w))
    (N : ℚ≥0) (δ : ℕ → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ m : ℕ → ℕ, ∀ i, P.map (RP Z) (OscE N (m i) (δ i)) < (i : ℝ≥0∞)⁻¹ := by
  have key : ∀ i, Tendsto (fun m => P.map (RP Z) (OscE N m (δ i))) atTop (𝓝 0) := by
    intro i
    have h := tendsto_measure_iInter_atTop (μ := P.map (RP Z))
      (fun m => (measurableSet_OscE (d := d) N m (δ i)).nullMeasurableSet) (OscE_anti N (δ i))
      ⟨0, measure_ne_top _ _⟩
    have h0 : P.map (RP Z) (⋂ m, OscE N m (δ i)) = 0 := by
      rw [Measure.map_apply hZm (MeasurableSet.iInter fun m => measurableSet_OscE N m (δ i))]
      have : RP Z ⁻¹' (⋂ m, OscE N m (δ i)) = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
        obtain ⟨m, hm⟩ := not_mem_OscE_of_continuous (hZc w) N (hδ i)
        exact hm (mem_iInter.1 hw m)
      rw [this, measure_empty]
    rw [h0] at h
    exact h
  have : ∀ i, ∃ m, P.map (RP Z) (OscE N m (δ i)) < (i : ℝ≥0∞)⁻¹ := by
    intro i
    rcases Nat.eq_zero_or_pos i with hi | hi
    · refine ⟨0, ?_⟩
      subst hi
      simp only [Nat.cast_zero, ENNReal.inv_zero]
      exact measure_lt_top _ _
    · exact ((key i).eventually (gt_mem_nhds (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top i)))).exists
  choose m hm using this
  exact ⟨m, hm⟩
def Nv (v : ℚ≥0) : ℕ := ⌈v⌉₊ + 1
lemma le_Nv (v : ℚ≥0) : (v : ℝ≥0) + 1 ≤ (Nv v : ℝ≥0) := by
  unfold Nv
  have h : (v : ℝ≥0) ≤ ((⌈v⌉₊ : ℕ) : ℝ≥0) := by
    have := Nat.le_ceil v
    exact_mod_cast this
  push_cast
  exact add_le_add h le_rfl
noncomputable def Jx (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ) (N : ℕ) (x : E d) : ℕ :=
  if h : ∃ k, dist x (cen N k) < rad N k / 8 then Nat.find h else 0
lemma Jx_spec {cen : ℕ → ℕ → E d} {rad : ℕ → ℕ → ℝ} {N : ℕ} {x : E d}
    (h : ∃ k, dist x (cen N k) < rad N k / 8) :
    dist x (cen N (Jx cen rad N x)) < rad N (Jx cen rad N x) / 8 := by
  unfold Jx; rw [dif_pos h]; exact Nat.find_spec h
lemma Jx_le {cen : ℕ → ℕ → E d} {rad : ℕ → ℕ → ℝ} {N : ℕ} {x : E d} {k : ℕ}
    (h : dist x (cen N k) < rad N k / 8) : Jx cen rad N x ≤ k := by
  have h' : ∃ k, dist x (cen N k) < rad N k / 8 := ⟨k, h⟩
  unfold Jx; rw [dif_pos h']; exact Nat.find_min' h' h
lemma measurable_Jx (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ) (N : ℕ) :
    Measurable (Jx cen rad N) := by
  refine measurable_to_countable' fun k => ?_
  by_cases hk : k = 0
  · subst hk
    have : Jx cen rad N ⁻¹' {0} = (Metric.ball (cen N 0) (rad N 0 / 8)) ∪
        ⋂ i, (Metric.ball (cen N i) (rad N i / 8))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, Metric.mem_ball, mem_iInter,
        mem_compl_iff, not_lt]
      constructor
      · intro h
        by_cases hx : ∃ k, dist x (cen N k) < rad N k / 8
        · left; have := Jx_spec hx; rwa [h] at this
        · right; push_neg at hx; exact hx
      · rintro (h | h)
        · exact Nat.le_zero.1 (Jx_le h)
        · have hx : ¬ ∃ k, dist x (cen N k) < rad N k / 8 := by
            push_neg; exact h
          unfold Jx; rw [dif_neg hx]
    rw [this]
    exact Metric.isOpen_ball.measurableSet.union (MeasurableSet.iInter fun i =>
      Metric.isOpen_ball.measurableSet.compl)
  · have : Jx cen rad N ⁻¹' {k} = Metric.ball (cen N k) (rad N k / 8) ∩
        ⋂ i, ⋂ (_ : i < k), (Metric.ball (cen N i) (rad N i / 8))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, Metric.mem_ball, mem_iInter,
        mem_compl_iff, not_lt]
      constructor
      · intro h
        have hx : ∃ k, dist x (cen N k) < rad N k / 8 := by
          by_contra hx
          unfold Jx at h; rw [dif_neg hx] at h; exact hk h.symm
        have h1 := Jx_spec hx
        rw [h] at h1
        refine ⟨h1, fun i hi => ?_⟩
        by_contra hc
        push_neg at hc
        have := Jx_le hc
        omega
      · rintro ⟨h1, h2⟩
        have hx : ∃ k, dist x (cen N k) < rad N k / 8 := ⟨k, h1⟩
        refine le_antisymm (Jx_le h1) ?_
        by_contra hc
        push_neg at hc
        exact absurd (Jx_spec hx) (not_lt.2 (h2 _ hc))
    rw [this]
    exact Metric.isOpen_ball.measurableSet.inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => Metric.isOpen_ball.measurableSet.compl)
section choices
variable (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ)
def Cond (v : ℚ≥0) (k : ℕ) (ν : Measure (E d)) (κm : Kernel (E d) (ℚ≥0 → E d) × (ℕ → ℕ)) :
    Prop :=
  GK (A (Nv v) k) (B (Nv v) k) v ν κm.1 ∧
    ∀ᵐ p ∂(ν ⊗ₘ κm.1), ∃ i, good (cen (Nv v) k) (rad (Nv v) k) 1 κm.2 i (sp p)
noncomputable def kern (v : ℚ≥0) (k : ℕ) (ν : Measure (E d)) : Kernel (E d) (ℚ≥0 → E d) :=
  if h : ∃ κm, Cond A B cen rad v k ν κm then h.choose.1 else Kernel.const _ (Measure.dirac 0)
noncomputable def mm (v : ℚ≥0) (k : ℕ) (ν : Measure (E d)) : ℕ → ℕ :=
  if h : ∃ κm, Cond A B cen rad v k ν κm then h.choose.2 else fun _ => 0
instance kern_markov (v : ℚ≥0) (k : ℕ) (ν : Measure (E d)) :
    IsMarkovKernel (kern A B cen rad v k ν) := by
  unfold kern
  split_ifs with h
  · exact h.choose_spec.1.1
  · infer_instance
lemma cond_choose {v : ℚ≥0} {k : ℕ} {ν : Measure (E d)} (h : ∃ κm, Cond A B cen rad v k ν κm) :
    Cond A B cen rad v k ν (kern A B cen rad v k ν, mm A B cen rad v k ν) := by
  unfold kern mm
  rw [dif_pos h, dif_pos h]
  exact h.choose_spec
noncomputable def rep (v : ℚ≥0) (k : ℕ) (ν : Measure (E d)) : (E d) → I → (ℚ≥0 → E d) :=
  (Kernel.exists_measurable_map_eq_unitInterval (kern A B cen rad v k ν)).choose
lemma measurable_rep (v : ℚ≥0) (k : ℕ) (ν : Measure (E d)) :
    Measurable (Function.uncurry (rep A B cen rad v k ν)) :=
  (Kernel.exists_measurable_map_eq_unitInterval (kern A B cen rad v k ν)).choose_spec.1
lemma map_rep (v : ℚ≥0) (k : ℕ) (ν : Measure (E d)) (x : E d) :
    (volume : Measure I).map (rep A B cen rad v k ν x) = kern A B cen rad v k ν x :=
  (Kernel.exists_measurable_map_eq_unitInterval (kern A B cen rad v k ν)).choose_spec.2 x
lemma exists_cond (v : ℚ≥0) (k : ℕ) (hrad : 0 < rad (Nv v) k)
    (hex : ∀ (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion (fun z => A (Nv v) k ((v : ℝ≥0) + z.1, z.2))
              (fun z => B (Nv v) k ((v : ℝ≥0) + z.1, z.2)) ν P X)
    (ν : Measure (E d)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, dist x (cen (Nv v) k) < rad (Nv v) k / 8) :
    ∃ κm, Cond A B cen rad v k ν κm := by
  obtain ⟨κ, hκ⟩ := exists_GK (a' := A (Nv v) k) (b' := B (Nv v) k) v ν (hex ν inferInstance)
  obtain ⟨hκM, Ω', m', P', hP', Z, hZc, hZ, hjoint⟩ := hκ
  let _ := m'
  set c := cen (Nv v) k
  set r := rad (Nv v) k
  have hZm := measurable_RP hZ.1
  obtain ⟨m, hm⟩ := exists_m_single P' hZm hZc 1 (fun i => r / 2 * (1 / 2) ^ (i + 3))
    (fun i => by positivity)
  refine ⟨(κ, m), ⟨hκM, Ω', m', P', hP', Z, hZc, hZ, hjoint⟩, ?_⟩
  have hbad : P'.map (RP Z) (⋂ i, OscE 1 (m i) (r / 2 * (1 / 2) ^ (i + 3))) = 0 :=
    le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun i =>
      (measure_mono (iInter_subset _ i)).trans (hm i).le) bot_le
  have hbad' : ∀ᵐ w ∂P', RP Z w ∉ ⋂ i, OscE 1 (m i) (r / 2 * (1 / 2) ^ (i + 3)) := by
    rw [Measure.map_apply hZm (MeasurableSet.iInter fun i => measurableSet_OscE _ _ _)] at hbad
    exact measure_eq_zero_iff_ae_notMem.1 hbad
  have hZ0 : ∀ᵐ w ∂P', dist (Z 0 w) c < r / 8 := by
    have h1 : ∀ᵐ x ∂(P'.map (Z 0)), dist x c < r / 8 := by rw [hZ.2.1]; exact hν
    exact ae_of_ae_map (measurable_eval' hZ.1 0).aemeasurable h1
  have hgoodZ : ∀ᵐ w ∂P', ∃ i, good c r 1 m i (RP Z w) := by
    filter_upwards [hbad', hZ0] with w hw h0
    by_contra hc
    push_neg at hc
    apply hw
    refine mem_iInter.2 fun i => ?_
    have h0' : dist (RP Z w 0) c < r / 8 := by simpa [RP] using h0
    obtain ⟨q1, q2, h1, h2, h3, h4⟩ := bad_osc c 1 m hrad h0' (hc i)
    simp only [OscE, mem_iUnion]
    exact ⟨q1, q2, ⟨h1, h2, h3⟩, h4⟩
  rw [hjoint]
  have hmeas : MeasurableSet {p : (E d) × (ℚ≥0 → E d) | ∃ i, good c r 1 m i (sp p)} := by
    have : {p : (E d) × (ℚ≥0 → E d) | ∃ i, good c r 1 m i (sp p)} =
        ⋃ i, sp ⁻¹' {π | good c r 1 m i π} := by ext p; simp
    rw [this]
    exact MeasurableSet.iUnion fun i => measurable_sp (measurableSet_good c r 1 m i)
  rw [ae_map_iff ((measurable_eval' hZ.1 0).prodMk hZm).aemeasurable hmeas]
  filter_upwards [hgoodZ] with w hw
  have e : sp (Z 0 w, RP Z w) = RP Z w := sp_of_continuous (hZc w)
  simpa [e] using hw
end choices
end EthierKurtz.EL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction unitInterval
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
attribute [local instance] Classical.propDecidable
section construction
variable (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ)
noncomputable def lab (X : ℝ≥0 → Om → E d) (τ : Om → ℚ≥0) (w : Om) : ℚ≥0 × ℕ :=
  (τ w, Jx cen rad (Nv (τ w)) (X (τ w) w))
noncomputable def rl (X : ℝ≥0 → Om → E d) (τ : Om → ℚ≥0) (ℓ : ℚ≥0 × ℕ) : Measure (E d) :=
  rlawG Pinf (X ℓ.1) (lab cen rad X τ) ℓ
noncomputable def zeta (X : ℝ≥0 → Om → E d) (τ : Om → ℚ≥0) (w : Om) (u : I) : ℚ≥0 → E d :=
  rep A B cen rad (lab cen rad X τ w).1 (lab cen rad X τ w).2 (rl cen rad X τ (lab cen rad X τ w))
    (X (τ w) w) u
noncomputable def Xn (X : ℝ≥0 → Om → E d) (τ : Om → ℚ≥0) (t : ℝ≥0) (p : Om × I) : E d :=
  if t ≤ ((τ p.1 : ℚ≥0) : ℝ≥0) then X t p.1
  else Wc (τ p.1) (X (τ p.1) p.1) (zeta A B cen rad X τ p.1 p.2) t
noncomputable def ruleL (X : ℝ≥0 → Om → E d) (τ : Om → ℚ≥0) (ℓ : ℚ≥0 × ℕ) :
    (ℚ≥0 → E d) → ℚ≥0 :=
  rule (cen (Nv ℓ.1) ℓ.2) (rad (Nv ℓ.1) ℓ.2) 1 (mm A B cen rad ℓ.1 ℓ.2 (rl cen rad X τ ℓ))
noncomputable def τn (X : ℝ≥0 → Om → E d) (τ : Om → ℚ≥0) (p : Om × I) : ℚ≥0 :=
  τ p.1 + ruleL A B cen rad X τ (lab cen rad X τ p.1)
    (sp (X (τ p.1) p.1, zeta A B cen rad X τ p.1 p.2))
variable (ξ0 : I → E d)
noncomputable def stage : ℕ → (ℝ≥0 → Om → E d) × (Om → ℚ≥0)
  | 0 => (fun _ w => ξ0 (w 0), fun _ => 0)
  | j + 1 => (fun t w => Xn A B cen rad (stage j).1 (stage j).2 t (w, w (j + 1)),
      fun w => τn A B cen rad (stage j).1 (stage j).2 (w, w (j + 1)))
lemma stage_succ_fst (j : ℕ) (t : ℝ≥0) (w : Om) :
    (stage A B cen rad ξ0 (j + 1)).1 t w =
      Xn A B cen rad (stage A B cen rad ξ0 j).1 (stage A B cen rad ξ0 j).2 t (w, w (j + 1)) := rfl
lemma stage_succ_snd (j : ℕ) (w : Om) :
    (stage A B cen rad ξ0 (j + 1)).2 w =
      τn A B cen rad (stage A B cen rad ξ0 j).1 (stage A B cen rad ξ0 j).2 (w, w (j + 1)) := rfl
end construction
section onestep
variable (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ)
    {X : ℝ≥0 → Om → E d} {τ : Om → ℚ≥0}
lemma measurable_cast_nnrat : Measurable (fun q : ℚ≥0 => (q : ℝ≥0)) := measurable_of_countable _
lemma measurable_Xtau (hX : Measurable (fun z : ℝ≥0 × Om => X z.1 z.2)) (hτ : Measurable τ) :
    Measurable (fun w => X (τ w) w) :=
  hX.comp ((measurable_cast_nnrat.comp hτ).prodMk measurable_id)
lemma measurable_lab (hX : Measurable (fun z : ℝ≥0 × Om => X z.1 z.2)) (hτ : Measurable τ) :
    Measurable (lab cen rad X τ) := by
  have hF : Measurable (fun p : (E d) × ℚ≥0 => Jx cen rad (Nv p.2) p.1) := by
    apply measurable_from_prod_countable_left
    intro v
    exact measurable_Jx cen rad (Nv v)
  have h1 : Measurable (fun w => (X (τ w) w, τ w)) := (measurable_Xtau hX hτ).prodMk hτ
  have h2 := hF.comp h1
  exact hτ.prodMk h2
lemma measurable_zeta (hX : Measurable (fun z : ℝ≥0 × Om => X z.1 z.2)) (hτ : Measurable τ) :
    Measurable (fun p : Om × I => zeta A B cen rad X τ p.1 p.2) := by
  have hF : Measurable (fun y : ((E d) × I) × (ℚ≥0 × ℕ) =>
      rep A B cen rad y.2.1 y.2.2 (rl cen rad X τ y.2) y.1.1 y.1.2) := by
    apply measurable_from_prod_countable_left
    intro ℓ
    exact measurable_rep A B cen rad ℓ.1 ℓ.2 (rl cen rad X τ ℓ)
  have := hF.comp ((((measurable_Xtau hX hτ).comp measurable_fst).prodMk measurable_snd).prodMk
    ((measurable_lab cen rad hX hτ).comp measurable_fst))
  exact this
lemma measurable_Xn (hX : Measurable (fun z : ℝ≥0 × Om => X z.1 z.2)) (hτ : Measurable τ) :
    Measurable (fun z : ℝ≥0 × (Om × I) => Xn A B cen rad X τ z.1 z.2) := by
  have hτr : Measurable (fun w => ((τ w : ℚ≥0) : ℝ≥0)) := measurable_cast_nnrat.comp hτ
  have hS : MeasurableSet {z : ℝ≥0 × (Om × I) | z.1 ≤ ((τ z.2.1 : ℚ≥0) : ℝ≥0)} :=
    measurableSet_le measurable_fst (hτr.comp (measurable_fst.comp measurable_snd))
  have h1 : Measurable (fun z : ℝ≥0 × (Om × I) => X z.1 z.2.1) :=
    hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hζ := measurable_zeta A B cen rad hX hτ
  have h2 : Measurable (fun z : ℝ≥0 × (Om × I) =>
      Wc (τ z.2.1) (X (τ z.2.1) z.2.1) (zeta A B cen rad X τ z.2.1 z.2.2) z.1) := by
    have hF : Measurable (fun y : (ℝ≥0 × (Om × I)) × ℚ≥0 =>
        Wc y.2 (X y.2 y.1.2.1) (zeta A B cen rad X τ y.1.2.1 y.1.2.2) y.1.1) := by
      refine measurable_from_prod_countable_left fun v => ?_
      have hp : Measurable (fun z : ℝ≥0 × (Om × I) =>
          (z.1, (X v z.2.1, zeta A B cen rad X τ z.2.1 z.2.2))) :=
        measurable_fst.prodMk (((measurable_eval' hX v).comp (measurable_fst.comp
          measurable_snd)).prodMk (hζ.comp measurable_snd))
      have := (measurable_Wc (d := d) v).comp hp
      simpa only [Function.comp_def] using this
    have := hF.comp (measurable_id.prodMk (hτ.comp (measurable_fst.comp measurable_snd)))
    simpa only [Function.comp_def, id] using this
  unfold Xn
  exact Measurable.ite hS h1 h2
lemma Xn_of_le {t : ℝ≥0} {p : Om × I} (ht : t ≤ τ p.1) : Xn A B cen rad X τ t p = X t p.1 := by
  unfold Xn; rw [if_pos ht]
lemma Xn_of_ge {t : ℝ≥0} {p : Om × I} (ht : (τ p.1 : ℝ≥0) ≤ t) :
    Xn A B cen rad X τ t p = Wc (τ p.1) (X (τ p.1) p.1) (zeta A B cen rad X τ p.1 p.2) t := by
  unfold Xn
  split_ifs with h
  · have : t = τ p.1 := le_antisymm h ht
    rw [this, Wc_self]
  · rfl
lemma Xn_continuous (hXc : ∀ w, Continuous (fun t => X t w)) (p : Om × I) :
    Continuous (fun t => Xn A B cen rad X τ t p) := by
  unfold Xn
  refine Continuous.if_le (hXc p.1) (Wc_continuous _ _ _) continuous_id continuous_const ?_
  intro u hu
  rw [hu, Wc_self]
lemma measurable_ruleL_apply (hX : Measurable (fun z : ℝ≥0 × Om => X z.1 z.2)) (hτ : Measurable τ)
    (hrad : ∀ N k, 0 < rad N k) :
    Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 × ℕ) => ruleL A B cen rad X τ p.2 p.1) := by
  apply measurable_from_prod_countable_left
  intro ℓ
  have h := measurable_rule (d := d) (cen (Nv ℓ.1) ℓ.2) (r := rad (Nv ℓ.1) ℓ.2) 1
    (mm A B cen rad ℓ.1 ℓ.2 (rl cen rad X τ ℓ)) (hrad (Nv ℓ.1) ℓ.2).le
  exact h
lemma measurable_τn (hX : Measurable (fun z : ℝ≥0 × Om => X z.1 z.2)) (hτ : Measurable τ)
    (hrad : ∀ N k, 0 < rad N k) : Measurable (τn A B cen rad X τ) := by
  unfold τn
  refine (hτ.comp measurable_fst).add ?_
  have h1 := measurable_ruleL_apply A B cen rad hX hτ hrad
  have h2 : Measurable (fun p : Om × I => sp (X (τ p.1) p.1, zeta A B cen rad X τ p.1 p.2)) :=
    measurable_sp.comp (((measurable_Xtau hX hτ).comp measurable_fst).prodMk
      (measurable_zeta A B cen rad hX hτ))
  have h3 := h1.comp (h2.prodMk ((measurable_lab cen rad hX hτ).comp measurable_fst))
  exact h3
lemma le_τn (p : Om × I) : τ p.1 ≤ τn A B cen rad X τ p := le_self_add
lemma zeta_trunc {j : ℕ} (hXd : ∀ t, DepOn j (X t)) (hτd : DepOn j τ) (w : Om) (u : I) :
    zeta A B cen rad X τ (trunc j w) u = zeta A B cen rad X τ w u := by
  have h1 : τ (trunc j w) = τ w := hτd w
  have h2 : X (τ w) (trunc j w) = X (τ w) w := hXd _ w
  have hl : lab cen rad X τ (trunc j w) = lab cen rad X τ w := by
    simp only [lab, h1, h2]
  simp only [zeta, hl, h1, h2]
lemma Xn_trunc {j : ℕ} (hXd : ∀ t, DepOn j (X t)) (hτd : DepOn j τ) (t : ℝ≥0) (w : Om) (u : I) :
    Xn A B cen rad X τ t (trunc j w, u) = Xn A B cen rad X τ t (w, u) := by
  have h1 : τ (trunc j w) = τ w := hτd w
  simp only [Xn, h1, hXd _ w, zeta_trunc A B cen rad hXd hτd w u]
lemma τn_trunc {j : ℕ} (hXd : ∀ t, DepOn j (X t)) (hτd : DepOn j τ) (w : Om) (u : I) :
    τn A B cen rad X τ (trunc j w, u) = τn A B cen rad X τ (w, u) := by
  have h1 : τ (trunc j w) = τ w := hτd w
  have hl : lab cen rad X τ (trunc j w) = lab cen rad X τ w := by
    simp only [lab, h1, hXd _ w]
  simp only [τn, h1, hl, hXd _ w, zeta_trunc A B cen rad hXd hτd w u]
lemma depOn_next_X {j : ℕ} (hXd : ∀ t, DepOn j (X t)) (hτd : DepOn j τ) (t : ℝ≥0) :
    DepOn (j + 1) (fun w => Xn A B cen rad X τ t (w, w (j + 1))) := by
  intro w
  have e1 : trunc j (trunc (j + 1) w) = trunc j w := trunc_trunc_of_le (Nat.le_succ j) w
  have e2 : trunc (j + 1) w (j + 1) = w (j + 1) := trunc_apply_of_le le_rfl w
  simp only
  rw [e2, ← Xn_trunc A B cen rad hXd hτd t (trunc (j + 1) w), e1, Xn_trunc A B cen rad hXd hτd]
lemma depOn_next_τ {j : ℕ} (hXd : ∀ t, DepOn j (X t)) (hτd : DepOn j τ) :
    DepOn (j + 1) (fun w => τn A B cen rad X τ (w, w (j + 1))) := by
  intro w
  have e1 : trunc j (trunc (j + 1) w) = trunc j w := trunc_trunc_of_le (Nat.le_succ j) w
  have e2 : trunc (j + 1) w (j + 1) = w (j + 1) := trunc_apply_of_le le_rfl w
  simp only
  rw [e2, ← τn_trunc A B cen rad hXd hτd (trunc (j + 1) w), e1, τn_trunc A B cen rad hXd hτd]
end onestep
section inv
variable (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ) (ξ0 : I → E d)
def SInv (j : ℕ) (X : ℝ≥0 → Om → E d) (τ : Om → ℚ≥0) : Prop :=
  (∀ t, DepOn j (X t)) ∧ DepOn j τ ∧ Measurable (fun z : ℝ≥0 × Om => X z.1 z.2) ∧
    Measurable τ ∧ (∀ w, Continuous (fun t => X t w)) ∧ (∀ w, X 0 w = ξ0 (w 0))
lemma sInv_stage (hξ : Measurable ξ0) (hrad : ∀ N k, 0 < rad N k) (j : ℕ) :
    SInv ξ0 j (stage A B cen rad ξ0 j).1 (stage A B cen rad ξ0 j).2 := by
  induction j with
  | zero =>
    refine ⟨fun t w => ?_, fun w => rfl, ?_, measurable_const, fun w => continuous_const,
      fun w => rfl⟩
    · show ξ0 (trunc 0 w 0) = ξ0 (w 0)
      rw [trunc_apply_of_le le_rfl]
    · exact hξ.comp ((measurable_pi_apply 0).comp measurable_snd)
  | succ j ih =>
    obtain ⟨hXd, hτd, hXm, hτm, hXc, hX0⟩ := ih
    refine ⟨fun t => depOn_next_X A B cen rad hXd hτd t, depOn_next_τ A B cen rad hXd hτd, ?_, ?_,
      fun w => Xn_continuous A B cen rad hXc _, fun w => ?_⟩
    · have := (measurable_Xn A B cen rad hXm hτm).comp
        (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_pi_apply (j + 1)).comp
          measurable_snd)))
      exact this
    · exact (measurable_τn A B cen rad hXm hτm hrad).comp
        (measurable_id.prodMk (measurable_pi_apply (j + 1)))
    · rw [stage_succ_fst, Xn_of_le A B cen rad (show (0 : ℝ≥0) ≤ _ from bot_le), hX0]
lemma stage_mono (j : ℕ) (w : Om) :
    (stage A B cen rad ξ0 j).2 w ≤ (stage A B cen rad ξ0 (j + 1)).2 w := by
  rw [stage_succ_snd]; exact le_τn A B cen rad _
lemma stage_agree (j : ℕ) (w : Om) {t : ℝ≥0} (ht : t ≤ (stage A B cen rad ξ0 j).2 w) :
    (stage A B cen rad ξ0 (j + 1)).1 t w = (stage A B cen rad ξ0 j).1 t w := by
  rw [stage_succ_fst, Xn_of_le A B cen rad ht]
end inv
end EthierKurtz.EL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction unitInterval
namespace EthierKurtz.EL
open EthierKurtz.C1 EthierKurtz.LOC
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
attribute [local instance] Classical.propDecidable
lemma GB_of_bound'
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) : GB a b := by
  obtain ⟨M, hM⟩ := h
  exact GB_of_local fun C _ => ⟨M, fun z _ => hM z⟩
lemma mpInc_eq_of_path {Ω Ω' : Type*}
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : (E d) → ℝ} {X : ℝ≥0 → Ω → E d} {Y : ℝ≥0 → Ω' → E d} {w : Ω} {w' : Ω'}
    (h : ∀ u, X u w = Y u w') (s t : ℝ≥0) :
    mpInc a b f X s t w = mpInc a b f Y s t w' := by
  have : (fun u => X u w) = (fun u => Y u w') := funext h
  simp only [mpInc, PI]
  rw [h t, h s]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  simp only [h]
section step
variable
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (A : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (B : ℕ → ℕ → (ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (cen : ℕ → ℕ → E d) (rad : ℕ → ℕ → ℝ)
theorem step_upTo (ha : Measurable a) (hb : Measurable b) (hgb : GB a b)
    (hA : ∀ N k, Measurable (A N k)) (hB : ∀ N k, Measurable (B N k))
    (hbd : ∀ N k, ∃ M : ℝ, ∀ z, ‖A N k z‖ ≤ M ∧ ‖B N k z‖ ≤ M)
    (hagr : ∀ (N k : ℕ) (t : ℝ≥0) (x : E d), t ≤ (N : ℝ≥0) → dist x (cen N k) < rad N k →
      A N k (t, x) = a (t, x) ∧ B N k (t, x) = b (t, x))
    (hrad : ∀ N k, 0 < rad N k)
    (hcov : ∀ N (x : E d), ∃ k, dist x (cen N k) < rad N k / 8)
    (hex : ∀ N k (s : ℝ≥0) (ν : Measure (E d)), IsProbabilityMeasure ν →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion (fun z => A N k (s + z.1, z.2))
              (fun z => B N k (s + z.1, z.2)) ν P X)
    (μ : Measure (E d)) (j : ℕ) {X : ℝ≥0 → Om → E d} {τ : Om → ℚ≥0}
    (hXd : ∀ t, DepOn j (X t)) (hτd : DepOn j τ)
    (hPS : SolvesUpTo a b μ Pinf X τ) :
    SolvesUpTo a b μ Pinf (fun t w => Xn A B cen rad X τ t (w, w (j + 1)))
      (fun w => τn A B cen rad X τ (w, w (j + 1))) := by
  obtain ⟨hXm, hτm, hX0, hMP⟩ := hPS
  have hcast := measurable_cast_nnrat
  have hpair : Measurable (fun w : Om => (w, w (j + 1))) :=
    measurable_id.prodMk (measurable_pi_apply (j + 1))
  have hXnm := measurable_Xn A B cen rad hXm hτm
  have hτnm := measurable_τn A B cen rad hXm hτm hrad
  set Xp : ℝ≥0 → Om → E d := fun t w => Xn A B cen rad X τ t (w, w (j + 1)) with hXp
  set τp : Om → ℚ≥0 := fun w => τn A B cen rad X τ (w, w (j + 1)) with hτp
  have hXpm : Measurable (fun z : ℝ≥0 × Om => Xp z.1 z.2) :=
    hXnm.comp (measurable_fst.prodMk (hpair.comp measurable_snd))
  have hτpm : Measurable τp := hτnm.comp hpair
  have hXpX : ∀ w (u : ℝ≥0), u ≤ τ w → Xp u w = X u w := fun w u hu =>
    Xn_of_le A B cen rad (p := (w, w (j + 1))) hu
  have hττp : ∀ w, τ w ≤ τp w := fun w => le_τn A B cen rad (w, w (j + 1))
  refine ⟨hXpm, hτpm, ?_, ?_⟩
  · have : Xp 0 = X 0 := funext fun w => hXpX w 0 bot_le
    rw [this, hX0]
  intro f hf hfc s t hst n rr hrr h
  obtain ⟨C, hC0, hC⟩ := mpInc_bound (Ω := Om) hgb hf hfc t
  obtain ⟨C', hC0', hC'⟩ := mpInc_bound (Ω := Om × I) hgb hf hfc t
  set Bh : ℝ := ∏ i, ‖h i‖ with hBh
  have hBh0 : 0 ≤ Bh := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hHb : ∀ {α : Type} (Y : ℝ≥0 → α → E d) (p : α), |∏ i, h i (Y (rr i) p)| ≤ Bh := by
    intro α Y p
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      fun i _ => (Real.norm_eq_abs _).symm ▸ (h i).norm_coe_le_norm _
  have hτr : Measurable (fun w => ((τ w : ℚ≥0) : ℝ≥0)) := hcast.comp hτm
  have hτpr : Measurable (fun w => ((τp w : ℚ≥0) : ℝ≥0)) := hcast.comp hτpm
  have hHpm : Measurable (fun w => ∏ i, h i (Xp (rr i) w)) :=
    Finset.measurable_prod _ fun i _ => (h i).continuous.measurable.comp (measurable_eval' hXpm _)
  have hτle : ∀ w, ((τ w : ℚ≥0) : ℝ≥0) ≤ ((τp w : ℚ≥0) : ℝ≥0) := fun w => by
    exact_mod_cast hττp w
  have hsplit : ∀ w, mpInc a b f Xp (min s (τp w)) (min t (τp w)) w =
      mpInc a b f Xp (min s (τ w)) (min t (τ w)) w +
        mpInc a b f Xp (min (max s (τ w)) (τp w)) (min (max t (τ w)) (τp w)) w := by
    intro w
    have e := mpInc_split hgb ha hb hXpm hf hfc (min_le_min_right ((τp w : ℚ≥0) : ℝ≥0) hst)
      ((τ w : ℚ≥0) : ℝ≥0) w
    have e1 : ∀ x : ℝ≥0, min (min x ((τp w : ℚ≥0) : ℝ≥0)) ((τ w : ℚ≥0) : ℝ≥0) =
        min x ((τ w : ℚ≥0) : ℝ≥0) := fun x => by
      rw [min_assoc, min_eq_right (hτle w)]
    have e2 : ∀ x : ℝ≥0, max (min x ((τp w : ℚ≥0) : ℝ≥0)) ((τ w : ℚ≥0) : ℝ≥0) =
        min (max x ((τ w : ℚ≥0) : ℝ≥0)) ((τp w : ℚ≥0) : ℝ≥0) := fun x => by
      rw [max_min_distrib_right, max_eq_left (hτle w)]
    rw [e, e1, e1, e2, e2]
  have hb1 : ∀ w, |mpInc a b f Xp (min s (τ w)) (min t (τ w)) w * ∏ i, h i (Xp (rr i) w)| ≤
      C * Bh := by
    intro w
    rw [abs_mul]
    exact mul_le_mul (hC Xp _ _ (min_le_min_right _ hst) (min_le_left _ _) w) (hHb Xp w)
      (abs_nonneg _) hC0
  have hcase : ∀ {Ω : Type} [MeasurableSpace Ω] (Y : ℝ≥0 → Ω → E d) (C1 : ℝ) (_ : 0 ≤ C1)
      (_ : ∀ (s' t' : ℝ≥0), s' ≤ t' → t' ≤ t → ∀ w, |mpInc a b f Y s' t' w| ≤ C1)
      (c c' : ℝ≥0) (_ : c ≤ c') (w : Ω),
      |mpInc a b f Y (min (max s c) c') (min (max t c) c') w| ≤ C1 := by
    intro Ω _ Y C1 hC1 hY c c' hcc' w
    rcases le_total t c with htc | hct
    · rw [max_eq_right (hst.trans htc), max_eq_right htc, mpInc_self]; simpa using hC1
    · exact hY _ _ (min_le_min_right _ (max_le_max_right _ hst))
        ((min_le_left _ _).trans (max_le le_rfl hct)) w
  have hb2 : ∀ w, |mpInc a b f Xp (min (max s (τ w)) (τp w)) (min (max t (τ w)) (τp w)) w *
      ∏ i, h i (Xp (rr i) w)| ≤ C * Bh := by
    intro w
    rw [abs_mul]
    exact mul_le_mul (hcase Xp C hC0 (fun s' t' h1 h2 w => hC Xp s' t' h1 h2 w) _ _ (hτle w) w)
      (hHb Xp w) (abs_nonneg _) hC0
  have hm1 : Measurable (fun w => mpInc a b f Xp (min s (τ w)) (min t (τ w)) w *
      ∏ i, h i (Xp (rr i) w)) :=
    (measurable_mpInc_var hgb ha hb hXpm hf hfc (measurable_const.min hτr)
      (measurable_const.min hτr)).mul hHpm
  have hm2 : Measurable (fun w => mpInc a b f Xp (min (max s (τ w)) (τp w))
      (min (max t (τ w)) (τp w)) w * ∏ i, h i (Xp (rr i) w)) :=
    (measurable_mpInc_var hgb ha hb hXpm hf hfc ((measurable_const.max hτr).min hτpr)
      ((measurable_const.max hτr).min hτpr)).mul hHpm
  show ∫ w, mpInc a b f Xp (min s (τp w)) (min t (τp w)) w * ∏ i, h i (Xp (rr i) w) ∂Pinf = 0
  simp_rw [hsplit, add_mul]
  rw [integral_add (integrable_of_bound hm1.aestronglyMeasurable hb1)
    (integrable_of_bound hm2.aestronglyMeasurable hb2)]
  have part1 : ∫ w, mpInc a b f Xp (min s (τ w)) (min t (τ w)) w *
      ∏ i, h i (Xp (rr i) w) ∂Pinf = 0 := by
    have hpt : ∀ w, mpInc a b f Xp (min s (τ w)) (min t (τ w)) w * ∏ i, h i (Xp (rr i) w) =
        mpInc a b f X (min s (τ w)) (min t (τ w)) w * ∏ i, h i (X (rr i) w) := by
      intro w
      by_cases hs : ((τ w : ℚ≥0) : ℝ≥0) ≤ s
      · rw [min_eq_right hs, min_eq_right (hs.trans hst), mpInc_self, mpInc_self, zero_mul,
          zero_mul]
      · push_neg at hs
        have hH : ∏ i, h i (Xp (rr i) w) = ∏ i, h i (X (rr i) w) :=
          Finset.prod_congr rfl fun i _ => by rw [hXpX w _ ((hrr i).trans hs.le)]
        rw [hH]
        congr 1
        exact mpInc_congr (min_le_min_right _ hst) (fun u _ hu => hXpX w u (hu.trans
          (min_le_right _ _))) (fun _ _ _ => ⟨rfl, rfl⟩)
    simp_rw [hpt]
    exact hMP f hf hfc s t hst n rr hrr h
  have part2 : ∫ w, mpInc a b f Xp (min (max s (τ w)) (τp w)) (min (max t (τ w)) (τp w)) w *
      ∏ i, h i (Xp (rr i) w) ∂Pinf = 0 := by
    set Xq : ℝ≥0 → Om × I → E d := Xn A B cen rad X τ with hXq
    set F : Om × I → ℝ := fun p =>
      mpInc a b f Xq (min (max s (τ p.1)) (τn A B cen rad X τ p))
        (min (max t (τ p.1)) (τn A B cen rad X τ p)) p * ∏ i, h i (Xq (rr i) p) with hF
    have hFm : Measurable F :=
      (measurable_mpInc_var hgb ha hb hXnm hf hfc
        ((measurable_const.max (hτr.comp measurable_fst)).min (hcast.comp hτnm))
        ((measurable_const.max (hτr.comp measurable_fst)).min (hcast.comp hτnm))).mul
        (Finset.measurable_prod _ fun i _ =>
          (h i).continuous.measurable.comp (measurable_eval' hXnm _))
    have hFb : ∀ p, |F p| ≤ C' * Bh := by
      intro p
      simp only [hF]
      rw [abs_mul]
      refine mul_le_mul (hcase Xq C' hC0' (fun s' t' h1 h2 w => hC' Xq s' t' h1 h2 w) _ _ ?_ p)
        (hHb Xq p) (abs_nonneg _) hC0'
      exact_mod_cast le_τn A B cen rad p
    have hFd : ∀ w u, F (trunc j w, u) = F (w, u) := by
      intro w u
      have hpath : ∀ v, Xq v (trunc j w, u) = Xq v (w, u) := fun v =>
        Xn_trunc A B cen rad hXd hτd v w u
      simp only [hF, hτd w, τn_trunc A B cen rad hXd hτd w u, hpath]
      congr 1
      exact mpInc_eq_of_path hpath _ _
    have hFw : ∀ w, mpInc a b f Xp (min (max s (τ w)) (τp w)) (min (max t (τ w)) (τp w)) w *
        ∏ i, h i (Xp (rr i) w) = F (w, w (j + 1)) := fun w => rfl
    simp_rw [hFw]
    rw [integral_next j hFm hFb hFd]
    refine integral_eq_zero_of_ae ?_
    have key : ∀ ℓ : ℚ≥0 × ℕ, ∀ᵐ w ∂Pinf, lab cen rad X τ w = ℓ →
        ∫ u, F (w, u) ∂volume = 0 := by
      rintro ⟨v, k⟩
      set N := Nv v with hN
      have hlabm := measurable_lab cen rad hXm hτm
      by_cases h0 : Pinf {w | lab cen rad X τ w = (v, k)} = 0
      · rw [ae_iff]
        refine measure_mono_null (fun w hw => ?_) h0
        simp only [Set.mem_setOf_eq, Classical.not_imp] at hw
        exact hw.1
      set ν := rl cen rad X τ (v, k) with hν
      have hXv : Measurable (X v) := measurable_eval' hXm _
      haveI hνP : IsProbabilityMeasure ν := rlawG_prob Pinf hXv hlabm (v, k)
      have hνball : ∀ᵐ x ∂ν, dist x (cen (Nv v) k) < rad (Nv v) k / 8 := by
        have := rlawG_ae_of_forall Pinf hXv hlabm (ℓ := (v, k))
          (S := Metric.ball (cen (Nv v) k) (rad (Nv v) k / 8)) Metric.isOpen_ball.measurableSet h0
          (fun w hw => by
            simp only [lab, Prod.mk.injEq] at hw
            obtain ⟨h1, h2⟩ := hw
            have hs := Jx_spec (cen := cen) (rad := rad) (hcov (Nv (τ w)) (X (τ w) w))
            rw [h2, h1] at hs
            rw [Metric.mem_ball]
            exact hs)
        filter_upwards [this] with x hx
        exact hx
      have hcond := cond_choose A B cen rad (exists_cond A B cen rad v k (hrad _ _)
        (fun ν' hν' => hex (Nv v) k v ν' hν') ν hνball)
      obtain ⟨hGK, hsucc⟩ := hcond
      set κ := kern A B cen rad v k ν with hκ
      set m := mm A B cen rad v k ν with hm
      have hgbv : GB (fun z => A (Nv v) k ((v : ℝ≥0) + z.1, z.2))
          (fun z => B (Nv v) k ((v : ℝ≥0) + z.1, z.2)) := by
        obtain ⟨M, hM⟩ := hbd (Nv v) k
        exact GB_of_bound' ⟨M, fun z => hM _⟩
      have hagree : ∀ u : ℝ≥0, u ≤ (v : ℝ≥0) + ((1 : ℚ≥0) : ℝ≥0) → ∀ x,
          dist x (cen (Nv v) k) < rad (Nv v) k →
          A (Nv v) k (u, x) = a (u, x) ∧ B (Nv v) k (u, x) = b (u, x) := by
        intro u hu x hx
        refine hagr _ _ u x (hu.trans ?_) hx
        have := le_Nv v
        simpa using this
      have hCL := cont_stop_zero ha hb (hA (Nv v) k) (hB (Nv v) k) hgb v hgbv hGK
        (cen (Nv v) k) (hrad _ _) 1 m hagree hsucc hf hfc hst rr hrr h
      have hCL' := ae_of_ae_rlawG Pinf hXv hlabm hCL
      filter_upwards [hCL'] with w hw hlw
      specialize hw hlw
      have hτv : τ w = v := congrArg Prod.fst hlw
      set x := X v w with hx
      have hXτ : X (τ w) w = x := by rw [hτv]
      have hζ : ∀ u, zeta A B cen rad X τ w u = rep A B cen rad v k ν x u := by
        intro u
        simp only [zeta, hlw, hXτ]
        rfl
      set Ψ : (ℚ≥0 → E d) → ℝ := fun ζ =>
        mpInc a b f (fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u)
          (min (max s v) (((v + rule (cen (Nv v) k) (rad (Nv v) k) 1 m (sp (x, ζ)) : ℚ≥0))
            : ℝ≥0))
          (min (max t v) (((v + rule (cen (Nv v) k) (rad (Nv v) k) 1 m (sp (x, ζ)) : ℚ≥0))
            : ℝ≥0)) (x, ζ) *
          ∏ i, (if (v : ℝ≥0) < rr i then h i (Wc v x ζ (rr i)) else 1) with hΨ
      set Hp : ℝ := ∏ i, (if (v : ℝ≥0) < rr i then 1 else h i (X (rr i) w)) with hHp
      have hFu : ∀ u, F (w, u) = Hp * Ψ (rep A B cen rad v k ν x u) := by
        intro u
        set ζ := rep A B cen rad v k ν x u with hζdef
        have hτn : τn A B cen rad X τ (w, u) =
            v + rule (cen (Nv v) k) (rad (Nv v) k) 1 m (sp (x, ζ)) := by
          simp only [τn, hlw, hXτ, hζ u, ruleL, hτv]
          rfl
        have hWv : ∀ u' : ℝ≥0, (v : ℝ≥0) ≤ u' → Xq u' (w, u) = Wc v x ζ u' := by
          intro u' hu'
          have := Xn_of_ge A B cen rad (X := X) (τ := τ) (p := (w, u)) (t := u')
            (by simpa [hτv] using hu')
          rw [hXq, this]
          simp only [hτv, hXτ, hζ u, ← hζdef]
          rw [show X v w = x from rfl]
        have hXv' : ∀ u' : ℝ≥0, u' ≤ (v : ℝ≥0) → Xq u' (w, u) = X u' w := by
          intro u' hu'
          exact Xn_of_le A B cen rad (p := (w, u)) (by simpa [hτv] using hu')
        have e1 : mpInc a b f Xq (min (max s (τ w)) (τn A B cen rad X τ (w, u)))
            (min (max t (τ w)) (τn A B cen rad X τ (w, u))) (w, u) =
            mpInc a b f (fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u)
              (min (max s v) (((v + rule (cen (Nv v) k) (rad (Nv v) k) 1 m (sp (x, ζ)) : ℚ≥0))
                : ℝ≥0))
              (min (max t v) (((v + rule (cen (Nv v) k) (rad (Nv v) k) 1 m (sp (x, ζ)) : ℚ≥0))
                : ℝ≥0)) (x, ζ) := by
          rw [hτn, hτv]
          refine mpInc_congr (min_le_min_right _ (max_le_max_right _ hst))
            (fun u' hu' _ => hWv u' ((le_min (le_max_right _ _) ?_).trans hu'))
            (fun _ _ _ => ⟨rfl, rfl⟩)
          push_cast
          exact le_self_add
        have e2 : ∏ i, h i (Xq (rr i) (w, u)) = Hp *
            ∏ i, (if (v : ℝ≥0) < rr i then h i (Wc v x ζ (rr i)) else 1) := by
          rw [hHp, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : (v : ℝ≥0) < rr i
          · simp only [hi, if_true, one_mul]; rw [hWv _ hi.le]
          · simp only [hi, if_false, mul_one]
            push_neg at hi
            rw [hXv' _ hi]
        simp only [hF, hΨ, e1, e2]
        ring
      have hΨm : Measurable Ψ := by
        have hT : Measurable (fun ζ : ℚ≥0 → E d => ((((v + rule (cen (Nv v) k) (rad (Nv v) k) 1 m
            (sp (x, ζ)) : ℚ≥0)) : ℝ≥0))) :=
          hcast.comp (measurable_const.add ((measurable_rule _ _ _ (hrad _ _).le).comp
            (measurable_sp.comp (measurable_const.prodMk measurable_id))))
        have hmp := measurable_mpInc_var (Ω := (E d) × (ℚ≥0 → E d)) hgb ha hb
          (X := fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u) (measurable_Wc v)
          hf hfc (α := fun p => min (max s v) ((((v + rule (cen (Nv v) k) (rad (Nv v) k) 1 m
            (sp p) : ℚ≥0)) : ℝ≥0)))
          (β := fun p => min (max t v) ((((v + rule (cen (Nv v) k) (rad (Nv v) k) 1 m
            (sp p) : ℚ≥0)) : ℝ≥0)))
          (measurable_const.min (hcast.comp (measurable_const.add
            ((measurable_rule _ _ _ (hrad _ _).le).comp measurable_sp))))
          (measurable_const.min (hcast.comp (measurable_const.add
            ((measurable_rule _ _ _ (hrad _ _).le).comp measurable_sp))))
        have hxm : Measurable (fun ζ : ℚ≥0 → E d => (x, ζ)) := measurable_const.prodMk measurable_id
        have h1 := hmp.comp hxm
        refine h1.mul ?_
        refine Finset.measurable_prod _ fun i _ => ?_
        by_cases hi : (v : ℝ≥0) < rr i
        · simp only [hi, if_true]
          exact (h i).continuous.measurable.comp ((measurable_eval'
            (X := fun u (p : (E d) × (ℚ≥0 → E d)) => Wc v p.1 p.2 u) (measurable_Wc v) (rr i)).comp
            hxm)
        · simp only [hi, if_false]; exact measurable_const
      calc ∫ u, F (w, u) ∂volume = ∫ u, Hp * Ψ (rep A B cen rad v k ν x u) ∂volume := by
            simp_rw [hFu]
        _ = Hp * ∫ ζ, Ψ ζ ∂(κ x) := by
            have hrepx : Measurable (rep A B cen rad v k ν x) :=
              (measurable_rep A B cen rad v k ν).comp (measurable_const.prodMk measurable_id)
            rw [integral_const_mul, ← map_rep A B cen rad v k ν x,
              integral_map hrepx.aemeasurable hΨm.aestronglyMeasurable]
        _ = 0 := by rw [hw, mul_zero]
    filter_upwards [ae_all_iff.2 key] with w hw
    exact hw _ rfl
  rw [part1, part2, add_zero]
end step
end EthierKurtz.EL


