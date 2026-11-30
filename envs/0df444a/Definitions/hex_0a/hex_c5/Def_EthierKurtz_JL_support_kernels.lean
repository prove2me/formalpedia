-- Prove2me | Definitions.hex_0a.hex_c5.Def_EthierKurtz_JL_support_kernels
-- name    : EthierKurtz_JL_support_kernels
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T19:42:45.137688+00:00
-- url     : https://prove2.me/theorems/0ac5d531-d1de-5ddf-8f04-7b6a93e2fff1
-- title:
--   Support library for localization uniqueness: local solution kernels and gluing
-- statement:
--   Support library for the localization uniqueness theorem for Lévy-type martingale problems (Ethier–Kurtz, Chapter 4, Theorem 6.2), building on `EthierKurtz_JL_support_paths`.
--
--   1. **Laws on path space.** A càdlàg solution $(\Omega,P,X)$ is transported to its law on rational path space; marginals and the martingale property are preserved.
--   2. **Measurable family of local solutions.** If the localized coefficients are well posed (existence and uniqueness of one-dimensional marginals for every start), then the solution law from every space-time point $(s,x)$ is unique and depends measurably on $(s,x)$ (`WP.kap`). The proof uses the weak topology on laws of paths with values in a compact ball, which is Polish, and the Lusin–Souslin theorem.
--   3. **Exit times and windows.** Exit times from open balls are stopping rules; a countable family of space-time windows whose cores cover $\mathbb R_{\ge0}\times\mathbb R^d$.
--   4. **Gluing.** A solution of the global problem started inside a window, glued at the window exit time with the local solution family, solves the local problem; hence its law stopped at the exit time equals the stopped law of the local solution (`claim`).
--
--   **Formalization Note.** This file is a support library containing lemmas as well as definitions, because the full development exceeds the size limit for a single proof file.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 4, Section 6, Theorem 6.2 (uniqueness by localization) and Section 4.4 (optional sampling, regular conditional distributions); Stroock–Varadhan, Multidimensional Diffusion Processes (1979), Chapter 6 (localization) and Theorem 6.6.1.

import Definitions.hex_7d.hex_49.Def_EthierKurtz_JL_support_paths
import Theorems.hex_58.hex_a5.Thm_EthierKurtz_levy_type_fdd_unique_of_marginal_unique
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
section law
variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → E d}
def sp (X : ℝ≥0 → Ω → E d) (w : Ω) : ℚ≥0 → E d := samp (fun t => X t w)
lemma measurable_sp (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) : Measurable (sp X) :=
  measurable_samp hX
variable (hrc : ∀ w, Rcll (fun t => X t w))
include hrc
lemma sp_good (w : Ω) : sp X w ∈ Good := (hrc w).good
lemma Rp_sp (t : ℝ≥0) (w : Ω) : Rp t (sp X w) = X t w := congrFun ((hrc w).R_samp) t
lemma Rp_comp_sp : (fun t (w : Ω) => Rp t (sp X w)) = X := by
  funext t w; exact Rp_sp hrc t w
lemma law_good {P : Measure Ω} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) :
    ∀ᵐ π ∂(P.map (sp X)), π ∈ Good := by
  exact (ae_map_iff (measurable_sp hX).aemeasurable measurableSet_Good).2 (ae_of_all _ (sp_good hrc))
lemma law_marg {P : Measure Ω} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (t : ℝ≥0) :
    (P.map (sp X)).map (Rp t) = P.map (X t) := by
  rw [Measure.map_map (measurable_Rp_apply t) (measurable_sp hX)]
  congr 1; funext w; exact Rp_sp hrc t w
lemma law_mpf {P : Measure Ω} (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : (E d) → ℝ} {G : ℝ≥0 × (E d) → ℝ} (hf : Continuous f) (hG : Measurable G)
    (hmp : MPf P X f G) : MPf (P.map (sp X)) Rp f G := by
  intro s t hst n r hr h
  rw [integral_map (measurable_sp hX).aemeasurable]
  · have := hmp s t hst n r hr h
    rw [← this]
    congr 1; funext w
    simp only [Rp_sp hrc]
    congr 2
    unfold PI
    simp only [Rp_sp hrc]
  · exact ((measurable_mpInc measurable_Rp hf hG s t).mul (Finset.measurable_prod _ fun i _ =>
      (h i).continuous.measurable.comp (measurable_Rp_apply (r i)))).aestronglyMeasurable
end law
lemma eq_of_fdd {L1 L2 : Measure (ℚ≥0 → E d)} [IsFiniteMeasure L1] [IsFiniteMeasure L2]
    (hg1 : ∀ᵐ π ∂L1, π ∈ Good) (hg2 : ∀ᵐ π ∂L2, π ∈ Good)
    (h : ∀ (n : ℕ) (t : Fin n → ℝ≥0), L1.map (fun π i => Rp (t i) π) = L2.map (fun π i => Rp (t i) π)) :
    L1 = L2 := by
  have hq : ∀ (n : ℕ) (q : Fin n → ℚ≥0), L1.map (fun π i => π (q i)) = L2.map (fun π i => π (q i)) := by
    intro n q
    have hm : Measurable (fun (π : ℚ≥0 → E d) (i : Fin n) => π (q i)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hm' : Measurable (fun (π : ℚ≥0 → E d) (i : Fin n) => Rp (q i : ℝ≥0) π) :=
      measurable_pi_lambda _ fun i => measurable_Rp_apply _
    have e1 : L1.map (fun π i => π (q i)) = L1.map (fun π i => Rp (q i : ℝ≥0) π) := by
      refine Measure.map_congr ?_
      filter_upwards [hg1] with π hπ
      funext i; simp [Rp, R_rat hπ]
    have e2 : L2.map (fun π i => π (q i)) = L2.map (fun π i => Rp (q i : ℝ≥0) π) := by
      refine Measure.map_congr ?_
      filter_upwards [hg2] with π hπ
      funext i; simp [Rp, R_rat hπ]
    rw [e1, e2]; exact h n _
  have hP : IsProjectiveLimit L1 (fun I => L2.map I.restrict) := by
    intro I
    set e := I.equivFin
    have hF : Measurable (fun (π : ℚ≥0 → E d) (j : Fin I.card) => π (e.symm j : ℚ≥0)) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply _
    have hgm : Measurable (fun (y : Fin I.card → E d) (i : I) => y (e i)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hc : (I.restrict : (ℚ≥0 → E d) → (I → E d)) =
        (fun (y : Fin I.card → E d) (i : I) => y (e i)) ∘
          (fun (π : ℚ≥0 → E d) (j : Fin I.card) => π (e.symm j : ℚ≥0)) := by
      funext π i; simp
    show L1.map I.restrict = L2.map I.restrict
    rw [hc, ← Measure.map_map hgm hF, ← Measure.map_map hgm hF, hq]
  refine (IsProjectiveLimit.unique (P := fun I => L2.map I.restrict) hP ?_)
  intro I; rfl
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
abbrev KK (d : ℕ) := Metric.closedBall (0 : E d) 1
def PMK (d : ℕ) := ProbabilityMeasure (ℚ≥0 → KK d)
instance : TopologicalSpace (PMK d) := inferInstanceAs (TopologicalSpace (ProbabilityMeasure (ℚ≥0 → KK d)))
instance : CompactSpace (PMK d) := inferInstanceAs (CompactSpace (ProbabilityMeasure (ℚ≥0 → KK d)))
instance : SecondCountableTopology (PMK d) :=
  inferInstanceAs (SecondCountableTopology (ProbabilityMeasure (ℚ≥0 → KK d)))
instance : TopologicalSpace.MetrizableSpace (PMK d) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (ProbabilityMeasure (ℚ≥0 → KK d)))
noncomputable instance : MeasurableSpace (PMK d) := borel _
instance : BorelSpace (PMK d) := ⟨rfl⟩
noncomputable instance : IsCompletelyMetrizableSpace (PMK d) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (PMK d)
  have : CompleteSpace (PMK d) := complete_of_compact
  infer_instance
instance : PolishSpace (PMK d) := inferInstance
instance : StandardBorelSpace (PMK d) := standardBorel_of_polish
noncomputable def toM (Q : PMK d) : Measure (ℚ≥0 → KK d) :=
  (show ProbabilityMeasure (ℚ≥0 → KK d) from Q).toMeasure
instance (Q : PMK d) : IsProbabilityMeasure (toM Q) := by unfold toM; infer_instance
lemma toM_injective : Function.Injective (toM (d := d)) := fun Q1 Q2 h =>
  ProbabilityMeasure.toMeasure_injective (Ω := ℚ≥0 → KK d) h
lemma measurable_toM : Measurable (toM (d := d)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {s | IsClosed s}) ?_ isPiSystem_isClosed ?_
  · rw [BorelSpace.measurable_eq (α := ℚ≥0 → KK d)]; exact borel_eq_generateFrom_isClosed
  · intro F (hF : IsClosed F)
    refine measurable_of_tendsto_metrizable (f := fun n (Q : PMK d) => ∫⁻ x, hF.apprSeq n x ∂(toM Q))
      (fun n => ?_) ?_
    · have hc : Continuous fun Q : PMK d =>
          ((show ProbabilityMeasure (ℚ≥0 → KK d) from Q).toFiniteMeasure.testAgainstNN (hF.apprSeq n) : ℝ≥0∞) :=
        ENNReal.continuous_coe.comp (ProbabilityMeasure.continuous_testAgainstNN_eval (hF.apprSeq n))
      convert hc.measurable using 1
      funext Q
      simp only [FiniteMeasure.testAgainstNN_coe_eq]
      rfl
    · rw [tendsto_pi_nhds]
      intro Q
      exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (toM Q)
noncomputable def jE (x : E d) : KK d :=
  ⟨(1 + ‖x‖)⁻¹ • x, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < 1 + ‖x‖), inv_mul_le_iff₀ (by positivity)]
    linarith⟩
noncomputable def ιE (y : KK d) : E d := (1 - ‖(y : E d)‖)⁻¹ • (y : E d)
lemma norm_jE (x : E d) : ‖((jE x : KK d) : E d)‖ = ‖x‖ / (1 + ‖x‖) := by
  simp only [jE, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 + ‖x‖)]
  rw [div_eq_inv_mul]
lemma norm_jE_lt (x : E d) : ‖((jE x : KK d) : E d)‖ < 1 := by
  rw [norm_jE, div_lt_one (by positivity)]; linarith
lemma ιE_jE (x : E d) : ιE (jE x) = x := by
  unfold ιE
  rw [norm_jE]
  have h1 : (0:ℝ) < 1 + ‖x‖ := by positivity
  have : 1 - ‖x‖ / (1 + ‖x‖) = (1 + ‖x‖)⁻¹ := by field_simp; ring
  rw [this, inv_inv]
  simp only [jE, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
lemma jE_ιE {y : KK d} (hy : ‖(y : E d)‖ < 1) : jE (ιE y) = y := by
  have h1 : (0:ℝ) < 1 - ‖(y : E d)‖ := by linarith
  have hn : ‖ιE y‖ = ‖(y : E d)‖ / (1 - ‖(y : E d)‖) := by
    simp only [ιE, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h1]; rw [div_eq_inv_mul]
  apply Subtype.ext
  simp only [jE]
  rw [hn]
  have : 1 + ‖(y : E d)‖ / (1 - ‖(y : E d)‖) = (1 - ‖(y : E d)‖)⁻¹ := by field_simp; ring
  rw [this, inv_inv]
  simp only [ιE, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
lemma continuous_jE : Continuous (jE (d := d)) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.add continuous_norm).inv₀ (fun x : E d =>
    (by have := norm_nonneg x; linarith : (1:ℝ) + ‖x‖ ≠ 0))).smul continuous_id
lemma measurable_ιE : Measurable (ιE (d := d)) := by
  unfold ιE
  exact ((measurable_const.sub (continuous_subtype_val.norm.measurable)).inv).smul
    continuous_subtype_val.measurable
noncomputable def jP (π : ℚ≥0 → E d) : ℚ≥0 → KK d := fun q => jE (π q)
noncomputable def ιP (ω : ℚ≥0 → KK d) : ℚ≥0 → E d := fun q => ιE (ω q)
lemma measurable_jP : Measurable (jP (d := d)) :=
  measurable_pi_lambda _ fun q => continuous_jE.measurable.comp (measurable_pi_apply q)
lemma measurable_ιP : Measurable (ιP (d := d)) :=
  measurable_pi_lambda _ fun q => measurable_ιE.comp (measurable_pi_apply q)
lemma ιP_jP (π : ℚ≥0 → E d) : ιP (jP π) = π := funext fun q => ιE_jE _
def OB (d : ℕ) : Set (ℚ≥0 → KK d) := {ω | ∀ q, ‖((ω q : KK d) : E d)‖ < 1}
lemma measurableSet_OB : MeasurableSet (OB d) := by
  have : OB d = ⋂ q : ℚ≥0, (fun ω : ℚ≥0 → KK d => ‖((ω q : KK d) : E d)‖) ⁻¹' Iio 1 := by
    ext ω; simp [OB]
  rw [this]
  exact MeasurableSet.iInter fun q =>
    ((continuous_subtype_val.norm).measurable.comp (measurable_pi_apply q)) measurableSet_Iio
lemma jP_ιP {ω : ℚ≥0 → KK d} (h : ω ∈ OB d) : jP (ιP ω) = ω := funext fun q => jE_ιE (h q)
lemma jP_mem (π : ℚ≥0 → E d) : jP π ∈ OB d := fun q => norm_jE_lt _
noncomputable def enc (L : Measure (ℚ≥0 → E d)) [IsProbabilityMeasure L] : PMK d :=
  (⟨L.map jP, Measure.isProbabilityMeasure_map measurable_jP.aemeasurable⟩ : ProbabilityMeasure _)
noncomputable def dec (Q : PMK d) : Measure (ℚ≥0 → E d) := (toM Q).map ιP
instance (Q : PMK d) : IsProbabilityMeasure (dec Q) :=
  Measure.isProbabilityMeasure_map measurable_ιP.aemeasurable
lemma toM_enc (L : Measure (ℚ≥0 → E d)) [IsProbabilityMeasure L] : toM (enc L) = L.map jP := rfl
lemma dec_enc (L : Measure (ℚ≥0 → E d)) [IsProbabilityMeasure L] : dec (enc L) = L := by
  rw [dec, toM_enc, Measure.map_map measurable_ιP measurable_jP]
  have : ιP ∘ jP = (id : (ℚ≥0 → E d) → (ℚ≥0 → E d)) := funext ιP_jP
  rw [this, Measure.map_id]
lemma enc_OB (L : Measure (ℚ≥0 → E d)) [IsProbabilityMeasure L] : toM (enc L) (OB d)ᶜ = 0 := by
  rw [toM_enc, Measure.map_apply measurable_jP measurableSet_OB.compl]
  have : jP ⁻¹' (OB d)ᶜ = (∅ : Set (ℚ≥0 → E d)) := by
    ext π; simp [jP_mem π]
  rw [this, measure_empty]
lemma map_dec {Q : PMK d} (hQ : toM Q (OB d)ᶜ = 0) : (dec Q).map jP = toM Q := by
  rw [dec, Measure.map_map measurable_jP measurable_ιP]
  conv_rhs => rw [← Measure.map_id (μ := toM Q)]
  refine Measure.map_congr ?_
  have : ∀ᵐ ω ∂(toM Q), ω ∈ OB d := measure_eq_zero_iff_ae_notMem.1 hQ |>.mono fun ω h => by
    simpa using h
  filter_upwards [this] with ω hω
  exact jP_ιP hω
lemma eq_of_dec_eq {Q1 Q2 : PMK d} (h1 : toM Q1 (OB d)ᶜ = 0) (h2 : toM Q2 (OB d)ᶜ = 0)
    (h : dec Q1 = dec Q2) : Q1 = Q2 :=
  toM_injective (by rw [← map_dec h1, ← map_dec h2, h])
lemma measurable_dec : Measurable (dec (d := d)) :=
  (Measure.measurable_map _ measurable_ιP).comp measurable_toM
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def sh {β : Type*} (s : ℝ≥0) (g : ℝ≥0 × (E d) → β) : ℝ≥0 × (E d) → β := fun z => g (z.1 + s, z.2)
lemma sh_sh {β : Type*} (s s' : ℝ≥0) (g : ℝ≥0 × (E d) → β) : sh s' (sh s g) = sh (s' + s) g := by
  funext z; simp [sh, add_assoc]
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)}
lemma Lop_sh (s : ℝ≥0) (f : (E d) → ℝ) (z : ℝ≥0 × E d) :
    Lop (sh s a) (sh s b) (sh s ν) f z = Lop a b ν f (z.1 + s, z.2) := rfl
lemma Reg.sh (h : Reg a b ν) (s : ℝ≥0) : Reg (sh s a) (sh s b) (sh s ν) := h.shift s
structure SolL (a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)) (b : ℝ≥0 × (E d) → (E d))
    (ν : ℝ≥0 × (E d) → Measure (E d)) (s : ℝ≥0) (x : E d) (L : Measure (ℚ≥0 → E d)) : Prop where
  prob : IsProbabilityMeasure L
  good : ∀ᵐ π ∂L, π ∈ Good
  init : L.map (Rp 0) = Measure.dirac x
  mpc : MPc (sh s a) (sh s b) (sh s ν) L
lemma SolL.solves (hreg : Reg a b ν) {s : ℝ≥0} {x : E d} {L : Measure (ℚ≥0 → E d)}
    (h : SolL a b ν s x L) :
    EthierKurtz.SolvesLevyTypeMartingaleProblem (sh s a) (sh s b) (sh s ν) (Measure.dirac x) L Rp := by
  have := h.prob
  exact ⟨measurable_Rp, h.init, fun f hf hfc => mpf_of_mpc (hreg.sh s) h.good h.mpc hf hfc⟩
structure WP (a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)) (b : ℝ≥0 × (E d) → (E d))
    (ν : ℝ≥0 × (E d) → Measure (E d)) : Prop where
  reg : Reg a b ν
  ex : ∀ (s : ℝ≥0) (μ' : Measure (E d)), IsProbabilityMeasure μ' →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → E d,
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun u => X u w) (Set.Ici t) t) ∧
                (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun u => X u w) (𝓝[<] t) (𝓝 l)) ∧
                EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
                  (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P X
  un : ∀ (s : ℝ≥0) (μ' : Measure (E d)), IsProbabilityMeasure μ' →
          ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
            letI : MeasurableSpace Ω₁ := m₁
            ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
              ∀ X₁ : ℝ≥0 → Ω₁ → E d,
                EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
                  (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₁ X₁ →
                ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
                  letI : MeasurableSpace Ω₂ := m₂
                  ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                    ∀ X₂ : ℝ≥0 → Ω₂ → E d,
                      EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a (z.1 + s, z.2))
                        (fun z => b (z.1 + s, z.2)) (fun z => ν (z.1 + s, z.2)) μ' P₂ X₂ →
                      ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂
section wp
variable (hw : WP a b ν)
include hw
lemma WP.unique {s : ℝ≥0} {x : E d} {L1 L2 : Measure (ℚ≥0 → E d)} (h1 : SolL a b ν s x L1)
    (h2 : SolL a b ν s x L2) : L1 = L2 := by
  have := h1.prob; have := h2.prob
  have hmarg : ∀ (s' : ℝ≥0) (μ' : Measure (E d)),
      IsProbabilityMeasure μ' →
      ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
        letI : MeasurableSpace Ω₁ := m₁
        ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
          ∀ X₁ : ℝ≥0 → Ω₁ → E d,
            EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => (sh s a) (z.1 + s', z.2))
              (fun z => (sh s b) (z.1 + s', z.2)) (fun z => (sh s ν) (z.1 + s', z.2)) μ' P₁ X₁ →
            ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
              letI : MeasurableSpace Ω₂ := m₂
              ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                ∀ X₂ : ℝ≥0 → Ω₂ → E d,
                  EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => (sh s a) (z.1 + s', z.2))
                    (fun z => (sh s b) (z.1 + s', z.2)) (fun z => (sh s ν) (z.1 + s', z.2)) μ' P₂ X₂ →
                  ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ := by
    intro s' μ' hμ' Ω₁ m₁ P₁ hP₁ X₁ hX₁ Ω₂ m₂ P₂ hP₂ X₂ hX₂ t
    have ea : (fun z : ℝ≥0 × E d => (sh s a) (z.1 + s', z.2)) = fun z => a (z.1 + (s' + s), z.2) := by
      funext z; simp [sh, add_assoc]
    have eb : (fun z : ℝ≥0 × E d => (sh s b) (z.1 + s', z.2)) = fun z => b (z.1 + (s' + s), z.2) := by
      funext z; simp [sh, add_assoc]
    have eν : (fun z : ℝ≥0 × E d => (sh s ν) (z.1 + s', z.2)) = fun z => ν (z.1 + (s' + s), z.2) := by
      funext z; simp [sh, add_assoc]
    rw [ea, eb, eν] at hX₁ hX₂
    exact hw.un (s' + s) μ' hμ' Ω₁ m₁ P₁ hP₁ X₁ hX₁ Ω₂ m₂ P₂ hP₂ X₂ hX₂ t
  refine eq_of_fdd h1.good h2.good fun n t => ?_
  exact EthierKurtz.levy_type_fdd_unique_of_marginal_unique d (sh s a) (sh s b) (sh s ν) hmarg
    (Measure.dirac x) (ℚ≥0 → E d) L1 Rp (h1.solves hw.reg) (ℚ≥0 → E d) L2 Rp (h2.solves hw.reg) n t
lemma WP.exists (s : ℝ≥0) (x : E d) : ∃ L, SolL a b ν s x L := by
  obtain ⟨Ω, m, P, hP, X, hr, hl, hX⟩ := hw.ex s (Measure.dirac x) inferInstance
  have hrc : ∀ w, Rcll (fun t => X t w) := fun w => ⟨hr w, hl w⟩
  obtain ⟨hXm, h0, hmp⟩ := hX
  refine ⟨P.map (sp X), ⟨Measure.isProbabilityMeasure_map (measurable_sp hXm).aemeasurable,
    law_good hrc hXm, ?_, ?_⟩⟩
  · rw [law_marg hrc hXm]; exact h0
  · refine mpc_of_mpf (hw.reg.sh s) (law_good hrc hXm) fun f hf hfc => ?_
    exact law_mpf hrc hXm hf.continuous ((hw.reg.sh s).meas hf) (hmp f hf hfc)
end wp
lemma init_iff {L : Measure (ℚ≥0 → E d)} [IsProbabilityMeasure L] (x : E d) :
    L.map (Rp 0) = Measure.dirac x ↔ L {π | Rp 0 π ≠ x} = 0 := by
  have hm := measurable_Rp_apply (d := d) 0
  have hs : MeasurableSet {π : ℚ≥0 → E d | Rp 0 π ≠ x} := (hm (measurableSet_singleton x)).compl
  constructor
  · intro h
    have : {π : ℚ≥0 → E d | Rp 0 π ≠ x} = Rp 0 ⁻¹' {x}ᶜ := rfl
    rw [this, ← Measure.map_apply hm (measurableSet_singleton x).compl, h]
    simp
  · intro h
    ext A hA
    rw [Measure.map_apply hm hA]
    by_cases hx : x ∈ A
    · rw [Measure.dirac_apply_of_mem hx]
      refine le_antisymm prob_le_one ?_
      have h1 : L {π | Rp 0 π ≠ x}ᶜ = 1 := by rw [prob_compl_eq_one_sub hs, h, tsub_zero]
      rw [← h1]
      exact measure_mono fun π (hπ : ¬ Rp 0 π ≠ x) => by simp only [not_not] at hπ; simpa [hπ] using hx
    · rw [Measure.dirac_apply' _ hA, indicator_of_notMem hx]
      exact measure_mono_null (fun π (hπ : Rp 0 π ∈ A) => fun h' : Rp 0 π = x => hx (h' ▸ hπ)) h
lemma measurable_PI_sh {G : ℝ≥0 × (E d) → ℝ} (hG : Measurable G) (s' t' : ℝ≥0) :
    Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => PI (sh p.1 G) Rp s' t' p.2) := by
  have h1 : Measurable (fun q : ℝ × (ℝ≥0 × (ℚ≥0 → E d)) => (q.1.toNNReal, q.2.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have h2 : Measurable (fun q : ℝ × (ℝ≥0 × (ℚ≥0 → E d)) => Rp q.1.toNNReal q.2.2) := by
    have := (measurable_Rp (d := d)).comp h1
    exact this
  have h3 : Measurable (fun q : ℝ × (ℝ≥0 × (ℚ≥0 → E d)) => q.1.toNNReal + q.2.1) :=
    (measurable_real_toNNReal.comp measurable_fst).add (measurable_fst.comp measurable_snd)
  have hm : Measurable (fun q : ℝ × (ℝ≥0 × (ℚ≥0 → E d)) =>
      G (q.1.toNNReal + q.2.1, Rp q.1.toNNReal q.2.2)) := by
    have := hG.comp (h3.prodMk h2)
    exact this
  have hsm : MeasureTheory.StronglyMeasurable (Function.uncurry
      (fun (u : ℝ) (p : ℝ≥0 × (ℚ≥0 → E d)) => G (u.toNNReal + p.1, Rp u.toNNReal p.2))) :=
    hm.stronglyMeasurable
  unfold PI sh
  simp only [intervalIntegral]
  exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (s' : ℝ) t'))).measurable).sub
    ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (t' : ℝ) s'))).measurable)
lemma measurable_mpInc_sh (hreg : Reg a b ν) {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (s' t' : ℝ≥0) :
    Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => mpInc f (Lop (sh p.1 a) (sh p.1 b) (sh p.1 ν) f) Rp s' t' p.2) := by
  unfold mpInc
  refine ((hf.continuous.measurable.comp ((measurable_Rp_apply t').comp measurable_snd)).sub
    (hf.continuous.measurable.comp ((measurable_Rp_apply s').comp measurable_snd))).sub ?_
  exact measurable_PI_sh (hreg.meas hf) s' t'
noncomputable def kD (d : ℕ) : Kernel (ℝ≥0 × (E d) × PMK d) (ℚ≥0 → E d) :=
  ⟨fun p => dec p.2.2, measurable_dec.comp (measurable_snd.comp measurable_snd)⟩
instance : IsMarkovKernel (kD d) := ⟨fun p => by
  show IsProbabilityMeasure (dec p.2.2); infer_instance⟩
def SS (a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)) (b : ℝ≥0 × (E d) → (E d))
    (ν : ℝ≥0 × (E d) → Measure (E d)) : Set (ℝ≥0 × (E d) × PMK d) :=
  {p | toM p.2.2 (OB d)ᶜ = 0 ∧ SolL a b ν p.1 p.2.1 (dec p.2.2)}
lemma measurableSet_SS (hreg : Reg a b ν) : MeasurableSet (SS a b ν) := by
  have hQ : Measurable (fun p : ℝ≥0 × (E d) × PMK d => p.2.2) := measurable_snd.comp measurable_snd
  have e : SS a b ν = {p | toM p.2.2 (OB d)ᶜ = 0} ∩ {p | dec p.2.2 Goodᶜ = 0} ∩
      {p | dec p.2.2 {π | Rp 0 π ≠ p.2.1} = 0} ∩
      ⋂ (k : ℕ) (s' : ℚ≥0) (t' : ℚ≥0) (c : CI) (_ : s' ≤ t') (_ : ∀ i, c.2.1 i ≤ s'),
        {p | ∫ π, (cylr c).indicator 1 π *
          mpInc (fs d k) (Lop (sh p.1 a) (sh p.1 b) (sh p.1 ν) (fs d k)) Rp (s' : ℝ≥0) (t' : ℝ≥0) π
            ∂(dec p.2.2) = 0} := by
    ext p
    simp only [SS, mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨h1, ae_iff.1 h2.good⟩, (init_iff _).1 h2.init⟩, fun k s' t' c hst hc => h2.mpc k s' t' c hst hc⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, ⟨inferInstance, ae_iff.2 h2, (init_iff _).2 h3, fun k s' t' c hst hc => h4 k s' t' c hst hc⟩⟩
  rw [e]
  refine ((((Measure.measurable_coe measurableSet_OB.compl).comp (measurable_toM.comp hQ))
    (measurableSet_singleton 0)).inter (((Measure.measurable_coe measurableSet_Good.compl).comp
    (measurable_dec.comp hQ)) (measurableSet_singleton 0))).inter ?_ |>.inter ?_
  · have hset : MeasurableSet {q : (ℝ≥0 × (E d) × PMK d) × (ℚ≥0 → E d) | Rp 0 q.2 ≠ q.1.2.1} :=
      (measurableSet_eq_fun ((measurable_Rp_apply 0).comp measurable_snd)
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).compl
    have hm : Measurable fun p : ℝ≥0 × (E d) × PMK d =>
        ∫⁻ π, {q : (ℝ≥0 × (E d) × PMK d) × (ℚ≥0 → E d) | Rp 0 q.2 ≠ q.1.2.1}.indicator 1 (p, π) ∂(kD d p) :=
      Measurable.lintegral_kernel_prod_right' ((measurable_one.indicator hset))
    have e2 : ∀ p : ℝ≥0 × (E d) × PMK d, ∫⁻ π, {q : (ℝ≥0 × (E d) × PMK d) × (ℚ≥0 → E d) |
        Rp 0 q.2 ≠ q.1.2.1}.indicator 1 (p, π) ∂(kD d p) = dec p.2.2 {π | Rp 0 π ≠ p.2.1} := by
      intro p
      have hs : MeasurableSet {π : ℚ≥0 → E d | Rp 0 π ≠ p.2.1} :=
        (measurableSet_eq_fun (measurable_Rp_apply 0) measurable_const).compl
      rw [← lintegral_indicator_one hs]
      rfl
    simp_rw [← e2]
    exact hm (measurableSet_singleton 0)
  · refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun s' => MeasurableSet.iInter fun t' =>
      MeasurableSet.iInter fun c => MeasurableSet.iInter fun hst => MeasurableSet.iInter fun hc => ?_
    obtain ⟨hk1, hk2⟩ := fs_cs (d := d) k
    have hF : Measurable (fun q : (ℝ≥0 × (E d) × PMK d) × (ℚ≥0 → E d) =>
        (cylr c).indicator 1 q.2 * mpInc (fs d k) (Lop (sh q.1.1 a) (sh q.1.1 b) (sh q.1.1 ν) (fs d k))
          Rp (s' : ℝ≥0) (t' : ℝ≥0) q.2) := by
      have hi : Measurable (fun q : (ℝ≥0 × (E d) × PMK d) × (ℚ≥0 → E d) =>
          (cylr c).indicator (1 : (ℚ≥0 → E d) → ℝ) q.2) :=
        (measurable_one.indicator (measurableSet_cyl c)).comp measurable_snd
      have hpr : Measurable (fun q : (ℝ≥0 × (E d) × PMK d) × (ℚ≥0 → E d) => (q.1.1, q.2)) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      have h2 := (measurable_mpInc_sh hreg hk1 (s' : ℝ≥0) (t' : ℝ≥0)).comp hpr
      exact hi.mul h2
    have hI : Measurable (fun p : ℝ≥0 × (E d) × PMK d => ∫ π, (cylr c).indicator 1 π *
          mpInc (fs d k) (Lop (sh p.1 a) (sh p.1 b) (sh p.1 ν) (fs d k)) Rp (s' : ℝ≥0) (t' : ℝ≥0) π
            ∂(kD d p)) :=
      (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := kD d)).measurable
    exact hI (measurableSet_singleton 0)
section kap
variable (hw : WP a b ν)
include hw
lemma WP.exists_unique_SS (s : ℝ≥0) (x : E d) : ∃! Q : PMK d, (s, x, Q) ∈ SS a b ν := by
  obtain ⟨L, hL⟩ := hw.exists s x
  have := hL.prob
  refine ⟨enc L, ⟨enc_OB L, by rw [dec_enc]; exact hL⟩, fun Q hQ => ?_⟩
  refine eq_of_dec_eq hQ.1 (enc_OB L) ?_
  rw [dec_enc]; exact hw.unique hQ.2 hL
theorem WP.kap : ∃ κ : ℝ≥0 × (E d) → Measure (ℚ≥0 → E d), Measurable κ ∧
    (∀ s x, SolL a b ν s x (κ (s, x))) ∧ ∀ s x L, SolL a b ν s x L → L = κ (s, x) := by
  choose g hg hgu using fun z : ℝ≥0 × E d => hw.exists_unique_SS z.1 z.2
  have hmg : Measurable g := by
    intro B hB
    have e : g ⁻¹' B = (fun p : ℝ≥0 × (E d) × PMK d => (p.1, p.2.1)) '' (SS a b ν ∩ {p | p.2.2 ∈ B}) := by
      ext z
      constructor
      · intro hz; exact ⟨(z.1, z.2, g z), ⟨hg z, hz⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpB⟩, rfl⟩
        have : g (p.1, p.2.1) = p.2.2 := (hgu (p.1, p.2.1) p.2.2 hp).symm
        show g (p.1, p.2.1) ∈ B
        rw [this]; exact hpB
    rw [e]
    refine MeasurableSet.image_of_measurable_injOn ((measurableSet_SS hw.reg).inter
      (hB.preimage (measurable_snd.comp measurable_snd))) (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd)) ?_
    rintro p ⟨hp, -⟩ p' ⟨hp', -⟩ hpp
    simp only [Prod.mk.injEq] at hpp
    obtain ⟨h1, h2⟩ := hpp
    have e1 : p.2.2 = g (p.1, p.2.1) := hgu (p.1, p.2.1) p.2.2 hp
    have e2 : p'.2.2 = g (p'.1, p'.2.1) := hgu (p'.1, p'.2.1) p'.2.2 hp'
    ext <;> simp_all
  refine ⟨fun z => dec (g z), measurable_dec.comp hmg, fun s x => (hg (s, x)).2, fun s x L hL => ?_⟩
  have := hL.prob
  have : enc L = g (s, x) := hgu (s, x) (enc L) ⟨enc_OB L, by rw [dec_enc]; exact hL⟩
  show L = dec (g (s, x))
  rw [← this, dec_enc]
end kap
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
noncomputable def τn (x0 : E d) (c : ℝ) (n : ℕ) (ζ : ℚ≥0 → E d) : ℝ≥0∞ :=
  ⨅ q : ℚ≥0, if c - 1 / ((n : ℝ) + 1) < dist (ζ q) x0 then (((q : ℝ≥0)) : ℝ≥0∞) else ⊤
noncomputable def τX (x0 : E d) (c : ℝ) (ζ : ℚ≥0 → E d) : ℝ≥0∞ := ⨆ n, τn x0 c n ζ
noncomputable def ex (x0 : E d) (c : ℝ) (C : ℝ≥0) (ζ : ℚ≥0 → E d) : ℝ≥0 :=
  (min (τX x0 c ζ) (C : ℝ≥0∞)).toNNReal
variable {x0 : E d} {c : ℝ}
lemma τn_le {n : ℕ} {ζ : ℚ≥0 → E d} {q : ℚ≥0} (h : c - 1 / ((n : ℝ) + 1) < dist (ζ q) x0) :
    τn x0 c n ζ ≤ ((q : ℝ≥0) : ℝ≥0∞) :=
  iInf_le_of_le q (by rw [if_pos h])
lemma le_τn {n : ℕ} {ζ : ℚ≥0 → E d} {v : ℝ≥0∞}
    (h : ∀ q : ℚ≥0, c - 1 / ((n : ℝ) + 1) < dist (ζ q) x0 → v ≤ ((q : ℝ≥0) : ℝ≥0∞)) :
    v ≤ τn x0 c n ζ :=
  le_iInf fun q => by split_ifs with hq; exacts [h q hq, le_top]
lemma τn_mono {n m : ℕ} (hnm : n ≤ m) (ζ : ℚ≥0 → E d) : τn x0 c n ζ ≤ τn x0 c m ζ := by
  refine le_τn fun q hq => τn_le (lt_of_le_of_lt ?_ hq)
  have : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  linarith
lemma τn_le_τX (n : ℕ) (ζ : ℚ≥0 → E d) : τn x0 c n ζ ≤ τX x0 c ζ := le_iSup (fun n => τn x0 c n ζ) n
lemma measurable_τn (n : ℕ) : Measurable (τn (d := d) x0 c n) := by
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_const ((measurable_pi_apply q).dist measurable_const)
lemma measurable_τX : Measurable (τX (d := d) x0 c) := Measurable.iSup fun n => measurable_τn n
lemma measurable_ex : Measurable (fun p : ℝ≥0 × (ℚ≥0 → E d) => ex x0 c p.1 p.2) :=
  ENNReal.measurable_toNNReal.comp ((measurable_τX.comp measurable_snd).min
    (measurable_coe_nnreal_ennreal.comp measurable_fst))
lemma coe_ex (C : ℝ≥0) (ζ : ℚ≥0 → E d) :
    ((ex x0 c C ζ : ℝ≥0) : ℝ≥0∞) = min (τX x0 c ζ) (C : ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
lemma ex_le (C : ℝ≥0) (ζ : ℚ≥0 → E d) : ex x0 c C ζ ≤ C := by
  have := coe_ex (x0 := x0) (c := c) C ζ
  have h2 : min (τX x0 c ζ) (C : ℝ≥0∞) ≤ C := min_le_right _ _
  rw [← this] at h2
  exact_mod_cast h2
lemma ex_le_τX (C : ℝ≥0) (ζ : ℚ≥0 → E d) : ((ex x0 c C ζ : ℝ≥0) : ℝ≥0∞) ≤ τX x0 c ζ := by
  rw [coe_ex]; exact min_le_left _ _
lemma dist_lt_of_lt_ex {ζ : ℚ≥0 → E d} (hζ : ζ ∈ Good) {C u : ℝ≥0} (hu : u < ex x0 c C ζ) :
    dist (R ζ u) x0 < c := by
  have hu' : (u : ℝ≥0∞) < τX x0 c ζ := lt_of_lt_of_le (by exact_mod_cast hu) (ex_le_τX C ζ)
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hu'
  have hcn : c - 1 / ((n : ℝ) + 1) < c := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  refine lt_of_le_of_lt ?_ hcn
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hδq⟩ := R_rlim hζ u (sub_pos.2 hcon)
  obtain ⟨w, hw1, hw2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hn
  have hlt : u < min w (u + δ) := lt_min (by exact_mod_cast hw1) (lt_add_of_pos_right u hδ)
  obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn hlt
  have hd := hδq q hq1 (lt_of_lt_of_le hq2 (min_le_right _ _))
  have hq : c - 1 / ((n : ℝ) + 1) < dist (ζ q) x0 := by
    have := dist_triangle (R ζ u) (ζ q) x0
    rw [dist_comm] at hd
    linarith
  have h1 := τn_le hq
  have h2 : ((q : ℝ≥0) : ℝ≥0∞) < w := by exact_mod_cast lt_of_lt_of_le hq2 (min_le_left _ _)
  exact absurd (lt_of_le_of_lt h1 (h2.trans hw2)) (lt_irrefl _)
lemma ex_pos {ζ : ℚ≥0 → E d} (hζ : ζ ∈ Good) (h0 : dist (R ζ 0) x0 < c) {C : ℝ≥0} (hC : 0 < C) :
    0 < ex x0 c C ζ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h0)
  set cn := c - 1 / ((n : ℝ) + 1)
  have hcn : dist (R ζ 0) x0 < cn := by simp only [cn]; linarith
  obtain ⟨δ, hδ, hδq⟩ := R_rlim hζ 0 (sub_pos.2 hcn)
  have hτ : ((δ : ℝ≥0) : ℝ≥0∞) ≤ τn x0 c n ζ := by
    refine le_τn fun q hq => ?_
    by_contra hlt
    push Not at hlt
    have hlt' : (q : ℝ≥0) < δ := by exact_mod_cast hlt
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ (q : ℝ≥0) from zero_le) with h | h
    · have hq0 : q = 0 := by exact_mod_cast h.symm
      have : ζ q = R ζ 0 := by rw [hq0]; have := R_rat hζ 0; simp only [NNRat.cast_zero] at this; rw [this]
      rw [this] at hq; linarith
    · have hd := hδq q h (by simpa using hlt')
      have := dist_triangle (ζ q) (R ζ 0) x0
      linarith
  have h1 : (min (δ : ℝ≥0∞) (C : ℝ≥0∞)) ≤ ex x0 c C ζ := by
    rw [coe_ex]
    exact min_le_min_right _ (hτ.trans (τn_le_τX n ζ))
  have h2 : (0 : ℝ≥0∞) < min (δ : ℝ≥0∞) (C : ℝ≥0∞) := lt_min (by exact_mod_cast hδ) (by exact_mod_cast hC)
  exact_mod_cast h2.trans_le h1
lemma min_τn_le {ζ ζ' : ℚ≥0 → E d} {t : ℝ≥0}
    (h : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t → ζ' q = ζ q) (n : ℕ) :
    min (τn x0 c n ζ) (t : ℝ≥0∞) ≤ min (τn x0 c n ζ') (t : ℝ≥0∞) := by
  refine le_min (le_τn fun q hq => ?_) (min_le_right _ _)
  by_cases hqt : (q : ℝ≥0) ≤ t
  · rw [h q hqt] at hq
    exact (min_le_left _ _).trans (τn_le hq)
  · push Not at hqt
    exact (min_le_right _ _).trans (by exact_mod_cast hqt.le)
lemma min_τn_eq {ζ ζ' : ℚ≥0 → E d} {t : ℝ≥0}
    (h : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t → ζ' q = ζ q) (n : ℕ) :
    min (τn x0 c n ζ') (t : ℝ≥0∞) = min (τn x0 c n ζ) (t : ℝ≥0∞) :=
  le_antisymm (min_τn_le (fun q hq => (h q hq).symm) n) (min_τn_le h n)
lemma dist_ge_of_τn_eq {ζ : ℚ≥0 → E d} (hζ : ζ ∈ Good) {t : ℝ≥0} {n : ℕ}
    (h : τn x0 c n ζ = t) : c - 1 / ((n : ℝ) + 1) ≤ dist (R ζ t) x0 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ, hδq⟩ := R_rlim hζ t (sub_pos.2 hlt)
  have : ((t + δ : ℝ≥0) : ℝ≥0∞) ≤ τn x0 c n ζ := by
    refine le_τn fun q hq => ?_
    have hle : (t : ℝ≥0∞) ≤ (q : ℝ≥0) := h ▸ τn_le hq
    have hle' : t ≤ (q : ℝ≥0) := by exact_mod_cast hle
    rcases eq_or_lt_of_le hle' with he | hlt'
    · have : ζ q = R ζ t := by rw [← R_rat hζ q, ← he]
      rw [this] at hq; linarith
    · by_contra hc
      push Not at hc
      have hc' : (q : ℝ≥0) < t + δ := by exact_mod_cast hc
      have hd := hδq q hlt' hc'
      have := dist_triangle (ζ q) (R ζ t) x0
      linarith
  rw [h] at this
  have : t + δ ≤ t := by exact_mod_cast this
  have : (0 : ℝ≥0) < δ := hδ
  exact absurd (lt_add_of_pos_right t hδ) (not_lt.2 ‹t + δ ≤ t›)
lemma τn_le_of_dist {ζ : ℚ≥0 → E d} (hζ : ζ ∈ Good) {t : ℝ≥0} (ht : c ≤ dist (R ζ t) x0) (n : ℕ) :
    τn x0 c n ζ ≤ t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw1, hw2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨δ, hδ, hδq⟩ := R_rlim hζ t hε
  have hlt' : t < min w (t + δ) := lt_min (by exact_mod_cast hw1) (lt_add_of_pos_right t hδ)
  obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn hlt'
  have hd := hδq q hq1 (lt_of_lt_of_le hq2 (min_le_right _ _))
  have hq : c - 1 / ((n : ℝ) + 1) < dist (ζ q) x0 := by
    have := dist_triangle (R ζ t) (ζ q) x0
    rw [dist_comm] at hd
    linarith
  have h1 := τn_le hq
  have h2 : ((q : ℝ≥0) : ℝ≥0∞) < w := by exact_mod_cast lt_of_lt_of_le hq2 (min_le_left _ _)
  exact absurd (lt_of_le_of_lt h1 (h2.trans hw2)) (lt_irrefl _)
lemma ex_sg (C : ℝ≥0) {π π' : ℚ≥0 → E d} (hπ : π ∈ Good) (hπ' : π' ∈ Good)
    (h : ∀ u ≤ ex x0 c C π, R π' u = R π u) : ex x0 c C π' = ex x0 c C π := by
  set t := ex x0 c C π with ht
  have hrat : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t → π' q = π q := fun q hq => by
    rw [← R_rat hπ q, ← R_rat hπ' q]; exact h q hq
  have hmin := fun n => min_τn_eq (x0 := x0) (c := c) hrat n
  have htX : (t : ℝ≥0∞) ≤ τX x0 c π := ex_le_τX C π
  have hsup : min (τX x0 c π') (t : ℝ≥0∞) = min (τX x0 c π) (t : ℝ≥0∞) := by
    unfold τX
    rw [min_comm, inf_iSup_eq, min_comm, inf_iSup_eq]
    congr 1; funext n; rw [min_comm, hmin n, min_comm]
  have hge : (t : ℝ≥0∞) ≤ τX x0 c π' := by
    have : min (τX x0 c π') (t : ℝ≥0∞) = t := by rw [hsup]; exact min_eq_right htX
    rw [← this]; exact min_le_left _ _
  suffices hs : min (τX x0 c π') (C : ℝ≥0∞) = min (τX x0 c π) (C : ℝ≥0∞) by
    rw [ht]; unfold ex; rw [hs]
  have htC : (t : ℝ≥0∞) = min (τX x0 c π) (C : ℝ≥0∞) := coe_ex C π
  rcases le_or_gt (C : ℝ≥0∞) (τX x0 c π) with hC | hC
  ·
    have h1 : min (τX x0 c π) (C : ℝ≥0∞) = C := min_eq_right hC
    rw [h1] at htC
    rw [h1, min_eq_right (htC ▸ hge)]
  · have h1 : min (τX x0 c π) (C : ℝ≥0∞) = τX x0 c π := min_eq_left hC.le
    rw [h1] at htC
    rw [h1]
    have key : τX x0 c π' = τX x0 c π := by
      refine le_antisymm ?_ (htC ▸ hge)
      by_cases hall : ∀ n, τn x0 c n π < t
      · refine iSup_le fun n => ?_
        have e := hmin n
        rw [min_eq_left (hall n).le] at e
        have : τn x0 c n π' < t := by
          by_contra hc; push Not at hc; rw [min_eq_right hc] at e; exact absurd e (ne_of_gt (hall n))
        rw [min_eq_left this.le] at e
        rw [e]; exact τn_le_τX n π
      · push Not at hall
        obtain ⟨n0, hn0⟩ := hall
        have heq : ∀ n ≥ n0, τn x0 c n π = t := fun n hn =>
          le_antisymm (htC ▸ τn_le_τX n π) (hn0.trans (τn_mono hn π))
        have hdist : c ≤ dist (R π t) x0 := by
          refine le_of_forall_pos_lt_add fun ε hε => ?_
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
          have := dist_ge_of_τn_eq hπ (heq (max m n0) (le_max_right _ _))
          have hmm : 1 / ((max m n0 : ℕ) + 1 : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_left m n0))
          linarith
        have hdist' : c ≤ dist (R π' t) x0 := by rw [h t le_rfl]; exact hdist
        rw [← htC]
        exact iSup_le fun n => τn_le_of_dist hπ' hdist' n
    rw [key]; exact h1
lemma measurable_ex' (C : ℝ≥0) : Measurable (ex (d := d) x0 c C) := by
  have h1 : Measurable (fun ζ : ℚ≥0 → E d => (C, ζ)) := measurable_const.prodMk measurable_id
  have := (measurable_ex (d := d) (x0 := x0) (c := c)).comp h1
  exact this
lemma isRule_ex (C : ℝ≥0) : IsRule (ex (d := d) x0 c C) :=
  ⟨measurable_ex' C, fun π hπ π' hπ' h => ex_sg C hπ hπ' h⟩
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
lemma exists_anc (T : Set ℝ≥0) : ∃ A : ℕ → ℝ≥0, (T.Nonempty → ∀ i, A i ∈ T) ∧ ∀ s ∈ T, ∃ i, A i ≤ s := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · exact ⟨fun _ => 0, fun h => absurd h (by simp [hT]), fun s hs => by simp [hT] at hs⟩
  by_cases hin : sInf T ∈ T
  · exact ⟨fun _ => sInf T, fun _ _ => hin, fun s hs => ⟨0, csInf_le (OrderBot.bddBelow T) hs⟩⟩
  have hex : ∀ i : ℕ, ∃ a ∈ T, a < sInf T + 1 / ((i : ℝ≥0) + 1) := fun i =>
    exists_lt_of_csInf_lt hT (lt_add_of_pos_right _ (by positivity))
  choose A hA hAlt using hex
  refine ⟨A, fun _ => hA, fun s hs => ?_⟩
  have hle : sInf T ≤ s := csInf_le (OrderBot.bddBelow T) hs
  have hlt : sInf T < s := lt_of_le_of_ne hle (fun h => hin (h ▸ hs))
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (s : ℝ) - sInf T by
    have : ((sInf T : ℝ≥0) : ℝ) < s := by exact_mod_cast hlt
    linarith)
  refine ⟨i, (hAlt i).le.trans ?_⟩
  have : ((sInf T + 1 / ((i : ℝ≥0) + 1) : ℝ≥0) : ℝ) ≤ s := by
    simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]; linarith
  exact_mod_cast this
section cover
variable (δf : ℝ≥0 × (E d) → ℝ≥0) (rf : ℝ≥0 × (E d) → ℝ)
def TT (j m l : ℕ) : Set ℝ≥0 :=
  {s₀ | (l : ℝ≥0) / ((m : ℝ≥0) + 1) ≤ s₀ ∧ s₀ < ((l : ℝ≥0) + 1) / ((m : ℝ≥0) + 1) ∧
    ∃ x₀ : E d, bs d j ⊆ Metric.ball x₀ (rf (s₀, x₀) / 2) ∧ 4 / ((m : ℝ≥0) + 1) < δf (s₀, x₀)}
noncomputable def AT (j m l : ℕ) : ℕ → ℝ≥0 := (exists_anc (TT δf rf j m l)).choose
open Classical in
noncomputable def AX (j m l i : ℕ) : E d :=
  if h : AT δf rf j m l i ∈ TT δf rf j m l then h.2.2.choose else 0
open Classical in
def coreI (p : ℕ × ℕ × ℕ × ℕ) : Set (ℝ≥0 × (E d)) :=
  if AT δf rf p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ TT δf rf p.1 p.2.1 p.2.2.1 then
    Ico (AT δf rf p.1 p.2.1 p.2.2.1 p.2.2.2)
      (AT δf rf p.1 p.2.1 p.2.2.1 p.2.2.2 + 2 / ((p.2.1 : ℝ≥0) + 1)) ×ˢ bs d p.1
  else ∅
noncomputable def eI (k : ℕ) : ℕ × ℕ × ℕ × ℕ := Denumerable.ofNat (ℕ × ℕ × ℕ × ℕ) k
def core (k : ℕ) : Set (ℝ≥0 × (E d)) := coreI δf rf (eI k)
noncomputable def ancT (k : ℕ) : ℝ≥0 := AT δf rf (eI k).1 (eI k).2.1 (eI k).2.2.1 (eI k).2.2.2
noncomputable def ancX (k : ℕ) : E d := AX δf rf (eI k).1 (eI k).2.1 (eI k).2.2.1 (eI k).2.2.2
lemma measurableSet_core (k : ℕ) : MeasurableSet (core δf rf k) := by
  unfold core coreI
  split_ifs
  · exact measurableSet_Ico.prod (isOpen_bs _).measurableSet
  · exact MeasurableSet.empty
lemma core_spec {k : ℕ} {z : ℝ≥0 × (E d)} (hz : z ∈ core δf rf k) :
    ancT δf rf k ≤ z.1 ∧ z.1 < ancT δf rf k + δf (ancT δf rf k, ancX δf rf k) / 2 ∧
      dist z.2 (ancX δf rf k) < rf (ancT δf rf k, ancX δf rf k) / 2 := by
  unfold core coreI at hz
  split_ifs at hz with h
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    have hX : ancX δf rf k = h.2.2.choose := by simp [ancX, AX, h]
    obtain ⟨hsub, hδ⟩ := h.2.2.choose_spec
    refine ⟨h1, lt_of_lt_of_le h2 ?_, ?_⟩
    · rw [hX]
      unfold ancT
      have : 2 / (((eI k).2.1 : ℝ≥0) + 1) ≤ δf (AT δf rf (eI k).1 (eI k).2.1 (eI k).2.2.1 (eI k).2.2.2,
          h.2.2.choose) / 2 := by
        rw [le_div_iff₀ (by norm_num), div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
        have : (4 : ℝ≥0) / (((eI k).2.1 : ℝ≥0) + 1) = 2 / (((eI k).2.1 : ℝ≥0) + 1) * 2 := by
          rw [div_mul_eq_mul_div]; norm_num
        rw [mul_comm] at this ⊢
        rw [← this]; exact hδ.le
      exact add_le_add le_rfl this
    · rw [hX]
      have := hsub h3
      rw [Metric.mem_ball] at this
      exact this
  · exact absurd hz (notMem_empty _)
variable {δf rf}
lemma core_cover (hδ : ∀ z, 0 < δf z) (hr : ∀ z, 0 < rf z) (z : ℝ≥0 × (E d)) :
    ∃ k, z ∈ core δf rf k := by
  obtain ⟨s, x⟩ := z
  obtain ⟨u, hu, hxu, husub⟩ := (TopologicalSpace.isBasis_countableBasis (E d)).exists_subset_of_mem_open
    (Metric.mem_ball_self (half_pos (hr (s, x)))) Metric.isOpen_ball
  have : u ∈ range (bs d) := by rw [range_bs]; exact mem_insert_of_mem _ hu
  obtain ⟨j, rfl⟩ := this
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / (δf (s, x) : ℝ))
  have hm' : 4 / ((m : ℝ≥0) + 1) < δf (s, x) := by
    have hδ0 := hδ (s, x)
    rw [← NNReal.coe_lt_coe]; push_cast
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by exact_mod_cast hδ0)] at hm
    nlinarith
  set l := ⌊(s : ℝ) * ((m : ℝ) + 1)⌋₊
  have hsl : s ∈ TT δf rf j m l := by
    refine ⟨?_, ?_, x, husub, hm'⟩
    · rw [← NNReal.coe_le_coe]; push_cast
      rw [div_le_iff₀ (by positivity)]
      exact Nat.floor_le (by positivity)
    · rw [← NNReal.coe_lt_coe]; push_cast
      rw [lt_div_iff₀ (by positivity)]
      exact Nat.lt_floor_add_one _
  obtain ⟨hAT, hAle⟩ := (exists_anc (TT δf rf j m l)).choose_spec
  obtain ⟨i, hi⟩ := hAle s hsl
  have hAi : AT δf rf j m l i ∈ TT δf rf j m l := hAT ⟨s, hsl⟩ i
  refine ⟨Encodable.encode (j, m, l, i), ?_⟩
  have he : eI (Encodable.encode (j, m, l, i)) = (j, m, l, i) := Denumerable.ofNat_encode _
  unfold core
  rw [he]
  unfold coreI
  simp only [hAi, if_true]
  refine ⟨⟨hi, ?_⟩, hxu⟩
  have h1 : ((l : ℝ≥0) / ((m : ℝ≥0) + 1) : ℝ≥0) ≤ AT δf rf j m l i := hAi.1
  have h2 := hsl.2.1
  rw [← NNReal.coe_lt_coe]; rw [← NNReal.coe_le_coe] at h1; rw [← NNReal.coe_lt_coe] at h2
  push_cast at h1 h2 ⊢
  have : ((l : ℝ) + 1) / ((m : ℝ) + 1) = (l : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
    field_simp
  have h3 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have h4 : (2 : ℝ) / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
  linarith
end cover
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
namespace IsRule
variable {ρ : (ℚ≥0 → E d) → ℝ≥0} (hρ : IsRule ρ)
include hρ
lemma ge_of_agree {π π' : ℚ≥0 → E d} (hπ : π ∈ Good) (hπ' : π' ∈ Good) {t : ℝ≥0}
    (h : ∀ u ≤ t, R π' u = R π u) (ht : t ≤ ρ π) : t ≤ ρ π' := by
  by_contra hlt
  push Not at hlt
  have := hρ.sg π' hπ' π hπ fun u hu => (h u (hu.trans hlt.le)).symm
  rw [this] at ht
  exact absurd hlt (not_lt.2 ht)
lemma eq_of_agree {π π' : ℚ≥0 → E d} (hπ : π ∈ Good) (hπ' : π' ∈ Good) {t : ℝ≥0}
    (h : ∀ u ≤ t, R π' u = R π u) (ht : ρ π ≤ t) : ρ π' = ρ π :=
  hρ.sg π hπ π' hπ' fun u hu => h u (hu.trans ht)
end IsRule
lemma isRule_min {ρ1 ρ2 : (ℚ≥0 → E d) → ℝ≥0} (h1 : IsRule ρ1) (h2 : IsRule ρ2) :
    IsRule (fun π => min (ρ1 π) (ρ2 π)) := by
  refine ⟨h1.meas.min h2.meas, fun π hπ π' hπ' h => ?_⟩
  rcases le_total (ρ1 π) (ρ2 π) with h12 | h21
  · rw [min_eq_left h12] at h ⊢
    have e1 : ρ1 π' = ρ1 π := h1.eq_of_agree hπ hπ' h le_rfl
    have e2 : ρ1 π ≤ ρ2 π' := h2.ge_of_agree hπ hπ' h h12
    rw [e1, min_eq_left e2]
  · rw [min_eq_right h21] at h ⊢
    have e1 : ρ2 π' = ρ2 π := h2.eq_of_agree hπ hπ' h le_rfl
    have e2 : ρ2 π ≤ ρ1 π' := h1.ge_of_agree hπ hπ' h h21
    rw [e1, min_eq_right e2]
lemma isRule_max {ρ1 ρ2 : (ℚ≥0 → E d) → ℝ≥0} (h1 : IsRule ρ1) (h2 : IsRule ρ2) :
    IsRule (fun π => max (ρ1 π) (ρ2 π)) := by
  refine ⟨h1.meas.max h2.meas, fun π hπ π' hπ' h => ?_⟩
  rw [h1.eq_of_agree hπ hπ' h (le_max_left _ _), h2.eq_of_agree hπ hπ' h (le_max_right _ _)]
lemma isRule_add_const {ρ : (ℚ≥0 → E d) → ℝ≥0} (h : IsRule ρ) (c : ℝ≥0) :
    IsRule (fun π => ρ π + c) := by
  refine ⟨h.meas.add_const c, fun π hπ π' hπ' hag => ?_⟩
  rw [h.eq_of_agree hπ hπ' hag le_self_add]
lemma isRule_iSup {ρ : ℕ → (ℚ≥0 → E d) → ℝ≥0} (h : ∀ n, IsRule (ρ n)) {T : ℝ≥0}
    (hT : ∀ n π, ρ n π ≤ T) : IsRule (fun π => ⨆ n, ρ n π) := by
  refine ⟨Measurable.iSup fun n => (h n).meas, fun π hπ π' hπ' hag => ?_⟩
  have hb : ∀ π, BddAbove (range fun n => ρ n π) := fun π => ⟨T, by rintro _ ⟨n, rfl⟩; exact hT n π⟩
  congr 1; funext n
  exact (h n).eq_of_agree hπ hπ' hag (le_ciSup (hb π) n)
section PIs
variable {G : ℝ≥0 × (E d) → ℝ}
lemma PI_congr {X Y : ℝ≥0 → (ℚ≥0 → E d) → E d} {G' : ℝ≥0 × (E d) → ℝ} {α β : ℝ≥0} (hαβ : α ≤ β)
    {π π' : ℚ≥0 → E d} (h : ∀ u : ℝ≥0, α < u → u < β → G (u, X u π) = G' (u, Y u π')) :
    PI G X α β π = PI G' Y α β π' := by
  unfold PI
  refine intervalIntegral.integral_congr_uIoo fun u hu => ?_
  rw [uIoo_of_le (by exact_mod_cast hαβ)] at hu
  have h0 : (0 : ℝ) ≤ u := le_trans (NNReal.coe_nonneg α) hu.1.le
  have h1 : α < u.toNNReal := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]; exact hu.1
  have h2 : u.toNNReal < β := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]; exact hu.2
  exact h _ h1 h2
lemma PI_shift {Y Z : ℚ≥0 → E d} {ρ s : ℝ≥0} (h : ∀ v : ℝ≥0, Rp v Y = Rp (v + ρ) Z) (α β : ℝ≥0) :
    PI (sh (s + ρ) G) Rp α β Y = PI (sh s G) Rp (α + ρ) (β + ρ) Z := by
  unfold PI
  rw [show ((α + ρ : ℝ≥0) : ℝ) = (α : ℝ) + ρ by push_cast; rfl,
    show ((β + ρ : ℝ≥0) : ℝ) = (β : ℝ) + ρ by push_cast; rfl,
    ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun v hv => ?_
  have h0 : (0 : ℝ) ≤ v := by
    rcases le_total (α : ℝ) β with hab | hab
    · rw [uIcc_of_le hab] at hv; exact le_trans (NNReal.coe_nonneg α) hv.1
    · rw [uIcc_of_ge hab] at hv; exact le_trans (NNReal.coe_nonneg β) hv.1
  have e : (v + ρ).toNNReal = v.toNNReal + ρ := by
    rw [Real.toNNReal_add h0 (NNReal.coe_nonneg ρ), Real.toNNReal_coe]
  simp only [sh, e, h]
  congr 2
  ring
end PIs
lemma mpInc_shift {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
    {ν : ℝ≥0 × (E d) → Measure (E d)} {f : (E d) → ℝ}
    {Y Z : ℚ≥0 → E d} {ρ s : ℝ≥0} (h : ∀ v : ℝ≥0, Rp v Y = Rp (v + ρ) Z) (α β : ℝ≥0) :
    mpInc f (Lop (sh (s + ρ) a) (sh (s + ρ) b) (sh (s + ρ) ν) f) Rp α β Y =
      mpInc f (Lop (sh s a) (sh s b) (sh s ν) f) Rp (α + ρ) (β + ρ) Z := by
  unfold mpInc
  rw [h α, h β]
  congr 1
  exact PI_shift (G := Lop a b ν f) h α β
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
section gluefacts
variable {ρ : (ℚ≥0 → E d) → ℝ≥0} (hρ : IsRule ρ) {ζ ζ' : ℚ≥0 → E d} (hζ : ζ ∈ Good) (hζ' : ζ' ∈ Good)
  (h0 : R ζ' 0 = R ζ (ρ ζ))
include hζ hζ' h0
lemma glue_agree : ∀ u ≤ ρ ζ, R (glue (ρ ζ) ζ ζ') u = R ζ u := by
  intro u hu
  rw [R_glue hζ hζ']
  rcases lt_or_eq_of_le hu with h | h
  · simp [h]
  · simp [h, h0]
lemma glue_after (v : ℝ≥0) : Rp v ζ' = Rp (v + ρ ζ) (glue (ρ ζ) ζ ζ') := by
  simp only [Rp]
  rw [R_glue hζ hζ']
  simp
include hρ
lemma glue_rule : ρ (glue (ρ ζ) ζ ζ') = ρ ζ :=
  hρ.eq_of_agree hζ (glue_good hζ hζ' _) (glue_agree hζ hζ' h0) le_rfl
lemma glue_st : st (ρ (glue (ρ ζ) ζ ζ')) (glue (ρ ζ) ζ ζ') = st (ρ ζ) ζ := by
  rw [glue_rule hρ hζ hζ' h0]
  funext q
  simp only [st, samp]
  exact glue_agree hζ hζ' h0 _ (min_le_right _ _)
end gluefacts
lemma cyl_st {c : CI} {s' t : ℝ≥0} (hc : ∀ i, (c.2.1 i : ℝ≥0) ≤ s') (hst : s' < t) {π : ℚ≥0 → E d}
    (hπ : π ∈ Good) : (cylr c).indicator (1 : (ℚ≥0 → E d) → ℝ) (st t π) =
      (cylr c).indicator 1 π := by
  have : st t π ∈ cylr c ↔ π ∈ cylr c := by
    simp only [cylr, mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    rw [st_eq_self hπ _ ((hc i).trans hst.le)]
  by_cases h : π ∈ cylr c
  · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.1 h'))]
lemma integral_fst_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [SFinite μ] {K : Kernel α β} [IsMarkovKernel K] {h : α → ℝ} (hh : AEStronglyMeasurable h μ) :
    ∫ p, h p.1 ∂(μ ⊗ₘ K) = ∫ a, h a ∂μ := by
  have e : (μ ⊗ₘ K).map Prod.fst = μ := Measure.fst_compProd μ K
  conv_rhs => rw [← e]
  rw [integral_map measurable_fst.aemeasurable (by rw [e]; exact hh)]
section window
variable {a a' : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b b' : ℝ≥0 × (E d) → (E d)}
  {ν ν' : ℝ≥0 × (E d) → Measure (E d)}
lemma Lop_congr_pt {f : (E d) → ℝ} {t : ℝ≥0} {y : E d} (ha : a' (t, y) = a (t, y))
    (hb : b' (t, y) = b (t, y)) (hν : ν' (t, y) = ν (t, y)) :
    Lop a' b' ν' f (t, y) = Lop a b ν f (t, y) := by
  simp only [Lop, EthierKurtz.levyTypeOperator, EthierKurtz.diffusionOperator, ha, hb, hν]
end window
section glue
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)}
  {a' : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b' : ℝ≥0 × (E d) → (E d)}
  {ν' : ℝ≥0 × (E d) → Measure (E d)}
  {κ : ℝ≥0 × (E d) → Measure (ℚ≥0 → E d)}
  {s0 : ℝ≥0} {x0 : E d} {δ0 : ℝ≥0} {r0 c : ℝ} {s C : ℝ≥0}
noncomputable def gK (κ : ℝ≥0 × (E d) → Measure (ℚ≥0 → E d)) (hκm : Measurable κ) (x0 : E d) (c : ℝ)
    (C s : ℝ≥0) : Kernel (ℚ≥0 → E d) (ℚ≥0 → E d) :=
  ⟨fun ζ => κ (s + ex x0 c C ζ, R ζ (ex x0 c C ζ)), by
    have h1 : Measurable (fun ζ : ℚ≥0 → E d => (ex x0 c C ζ, ζ)) := (measurable_ex' C).prodMk measurable_id
    have h2 : Measurable (fun ζ : ℚ≥0 → E d => R ζ (ex x0 c C ζ)) := by
      have := (measurable_R (d := d)).comp h1
      exact this
    exact hκm.comp ((measurable_const.add (measurable_ex' C)).prodMk h2)⟩
noncomputable def gΓ (x0 : E d) (c : ℝ) (C : ℝ≥0) (p : (ℚ≥0 → E d) × (ℚ≥0 → E d)) : ℚ≥0 → E d :=
  glue (ex x0 c C p.1) p.1 p.2
lemma measurable_gΓ : Measurable (gΓ (d := d) x0 c C) := by
  have h : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) => (ex x0 c C p.1, p.1, p.2)) :=
    ((measurable_ex' C).comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd)
  have := (measurable_glue (d := d)).comp h
  exact this
variable (hreg : Reg a b ν) (hwr : Reg a' b' ν') (hκm : Measurable κ)
  (hκs : ∀ s x, SolL a' b' ν' s x (κ (s, x)))
  (hag : ∀ (t : ℝ≥0) (x : E d), s0 ≤ t → t ≤ s0 + δ0 → ‖x - x0‖ < r0 →
    a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x) ∧ ν' (t, x) = ν (t, x))
  (hcr : c ≤ r0) (hs0 : s0 ≤ s) (hsC : s + C ≤ s0 + δ0)
lemma gK_markov (hκs : ∀ s x, SolL a' b' ν' s x (κ (s, x))) :
    IsMarkovKernel (gK κ hκm x0 c C s) :=
  ⟨fun ζ => (hκs _ _).prob⟩
include hag hcr hs0 hsC in
lemma Lop_window {f : (E d) → ℝ} {ζ : ℚ≥0 → E d} (hζ : ζ ∈ Good) {u : ℝ≥0} (hu : u < ex x0 c C ζ) :
    Lop (sh s a') (sh s b') (sh s ν') f (u, R ζ u) = Lop (sh s a) (sh s b) (sh s ν) f (u, R ζ u) := by
  rw [Lop_sh, Lop_sh]
  have hd := dist_lt_of_lt_ex hζ hu
  have hle : u ≤ C := hu.le.trans (ex_le C ζ)
  obtain ⟨h1, h2, h3⟩ := hag (u + s) (R ζ u) (hs0.trans le_add_self)
    (by calc u + s = s + u := add_comm _ _
      _ ≤ s + C := add_le_add le_rfl hle
      _ ≤ s0 + δ0 := hsC)
    (by rw [← dist_eq_norm]; linarith)
  exact Lop_congr_pt h1 h2 h3
noncomputable def gQ (κ : ℝ≥0 × (E d) → Measure (ℚ≥0 → E d)) (hκm : Measurable κ) (x0 : E d) (c : ℝ)
    (C s : ℝ≥0) (Q : Measure (ℚ≥0 → E d)) : Measure (ℚ≥0 → E d) :=
  (Q ⊗ₘ gK κ hκm x0 c C s).map (gΓ x0 c C)
variable {Q : Measure (ℚ≥0 → E d)} {x : E d}
include hκs in
lemma gQ_ae (hQ : SolL a b ν s x Q) :
    ∀ᵐ p ∂(Q ⊗ₘ gK κ hκm x0 c C s), p.1 ∈ Good ∧ p.2 ∈ Good ∧
      R p.2 0 = R p.1 (ex x0 c C p.1) ∧ R p.1 0 = x := by
  have := hQ.prob
  have hinit : ∀ᵐ ζ ∂Q, R ζ 0 = x := by
    have h := (init_iff x).1 hQ.init
    rw [ae_iff]; simpa [Rp] using h
  refine Measure.ae_compProd_of_ae_ae ?_ ?_
  · have h1 : MeasurableSet {p : (ℚ≥0 → E d) × (ℚ≥0 → E d) | R p.2 0 = R p.1 (ex x0 c C p.1)} := by
      refine measurableSet_eq_fun ((measurable_Rp_apply 0).comp measurable_snd) ?_
      have hh : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) => (ex x0 c C p.1, p.1)) :=
        ((measurable_ex' C).comp measurable_fst).prodMk measurable_fst
      have := (measurable_R (d := d)).comp hh
      exact this
    have h2 : MeasurableSet {p : (ℚ≥0 → E d) × (ℚ≥0 → E d) | R p.1 0 = x} :=
      measurableSet_eq_fun ((measurable_Rp_apply 0).comp measurable_fst) measurable_const
    exact (measurableSet_Good.preimage measurable_fst).inter ((measurableSet_Good.preimage measurable_snd).inter
      (h1.inter h2))
  · filter_upwards [hQ.good, hinit] with ζ hζ hx
    have hs := hκs (s + ex x0 c C ζ) (R ζ (ex x0 c C ζ))
    have := hs.prob
    have hi : ∀ᵐ ζ' ∂(κ (s + ex x0 c C ζ, R ζ (ex x0 c C ζ))), R ζ' 0 = R ζ (ex x0 c C ζ) := by
      have h := (init_iff _).1 hs.init
      rw [ae_iff]; simpa [Rp] using h
    show ∀ᵐ ζ' ∂(κ (s + ex x0 c C ζ, R ζ (ex x0 c C ζ))), _
    filter_upwards [hs.good, hi] with ζ' hζ' h0
    exact ⟨hζ, hζ', h0, hx⟩
end glue
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
section glue2
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)}
  {a' : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b' : ℝ≥0 × (E d) → (E d)}
  {ν' : ℝ≥0 × (E d) → Measure (E d)}
  {κ : ℝ≥0 × (E d) → Measure (ℚ≥0 → E d)}
  {s0 : ℝ≥0} {x0 : E d} {δ0 : ℝ≥0} {r0 c : ℝ} {s C : ℝ≥0}
  (hreg : Reg a b ν) (hwr : Reg a' b' ν') (hκm : Measurable κ)
  (hκs : ∀ s x, SolL a' b' ν' s x (κ (s, x)))
  (hag : ∀ (t : ℝ≥0) (x : E d), s0 ≤ t → t ≤ s0 + δ0 → ‖x - x0‖ < r0 →
    a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x) ∧ ν' (t, x) = ν (t, x))
  (hcr : c ≤ r0) (hs0 : s0 ≤ s) (hsC : s + C ≤ s0 + δ0)
  {Q : Measure (ℚ≥0 → E d)} {x : E d}
include hreg hwr hκs hag hcr hs0 hsC in
lemma gQ_mpc1 (hQ : SolL a b ν s x Q) (k : ℕ) (s' t' : ℚ≥0) (c' : CI) (hst : s' ≤ t')
    (hc : ∀ i, c'.2.1 i ≤ s') :
    ∫ π, (cylr c').indicator 1 π *
      mpInc (fs d k) (Lop (sh s a') (sh s b') (sh s ν') (fs d k)) Rp (s' : ℝ≥0) (t' : ℝ≥0) π
        ∂(gQ κ hκm x0 c C s Q) = 0 := by
  have := hQ.prob
  have := gK_markov hκm (x0 := x0) (c := c) (C := C) (s := s) hκs
  have hρ : IsRule (ex x0 c C) := isRule_ex C
  have hae := gQ_ae (x0 := x0) (c := c) (C := C) hκm hκs hQ
  obtain ⟨hf1, hf2⟩ := fs_cs (d := d) k
  obtain ⟨B, hB⟩ := bound_of_cs hf1 hf2
  obtain ⟨C1, -, hC1⟩ := (hwr.sh s).bound hf1 hf2
  obtain ⟨Cg, -, hCg⟩ := (hreg.sh s).bound hf1 hf2
  have hG'm := (hwr.sh s).meas hf1
  have hGm := (hreg.sh s).meas hf1
  have hST : (s' : ℝ≥0) ≤ (t' : ℝ≥0) := by exact_mod_cast hst
  have hcS : ∀ i, (c'.2.1 i : ℝ≥0) ≤ (s' : ℝ≥0) := fun i => by exact_mod_cast hc i
  set S' : ℝ≥0 := (s' : ℝ≥0)
  set T' : ℝ≥0 := (t' : ℝ≥0)
  set f := fs d k
  set G' := Lop (sh s a') (sh s b') (sh s ν') f
  set G := Lop (sh s a) (sh s b) (sh s ν) f
  set K := gK κ hκm x0 c C s
  let β2 : (ℚ≥0 → E d) → ℝ≥0 := fun ζ => max S' (min T' (ex x0 c C ζ))
  have hβm : Measurable β2 := measurable_const.max (measurable_const.min hρ.meas)
  have hSβ : ∀ ζ, S' ≤ β2 ζ := fun ζ => le_max_left _ _
  have hβT : ∀ ζ, β2 ζ ≤ T' := fun ζ => max_le hST (min_le_left _ _)
  have hΓ := measurable_gΓ (d := d) (x0 := x0) (c := c) (C := C)
  have hX : Measurable (fun z : ℝ≥0 × ((ℚ≥0 → E d) × (ℚ≥0 → E d)) => Rp z.1 (gΓ x0 c C z.2)) := by
    have h1 : Measurable (fun z : ℝ≥0 × ((ℚ≥0 → E d) × (ℚ≥0 → E d)) => (z.1, gΓ x0 c C z.2)) :=
      measurable_fst.prodMk (hΓ.comp measurable_snd)
    have := (measurable_Rp (d := d)).comp h1
    exact this
  have hind : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
      (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p)) :=
    (measurable_one.indicator (measurableSet_cyl c')).comp hΓ
  have hind1 : ∀ π, |(cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) π| ≤ 1 := fun π => by
    by_cases h : π ∈ cylr c' <;> simp [h]
  have hmA : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
      mpInc f G' Rp S' (β2 p.1) (gΓ x0 c C p)) := by
    have := measurable_mpInc_var (X := fun t p => Rp t (gΓ x0 c C p)) hX hf1.continuous hG'm hC1
      (α := fun _ => S') (β := fun p => β2 p.1) measurable_const (hβm.comp measurable_fst)
    exact this
  have hmB : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
      mpInc f G' Rp (β2 p.1) T' (gΓ x0 c C p)) := by
    have := measurable_mpInc_var (X := fun t p => Rp t (gΓ x0 c C p)) hX hf1.continuous hG'm hC1
      (α := fun p => β2 p.1) (β := fun _ => T') (hβm.comp measurable_fst) measurable_const
    exact this
  have hKA : ∀ p : (ℚ≥0 → E d) × (ℚ≥0 → E d), |(cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p) *
      mpInc f G' Rp S' (β2 p.1) (gΓ x0 c C p)| ≤ B + B + C1 * (β2 p.1 - S') := fun p => by
    rw [abs_mul]
    have h := abs_mpInc_le (X := Rp) hB hC1 (hSβ p.1) (gΓ x0 c C p)
    have h0 : 0 ≤ |mpInc f G' Rp S' (β2 p.1) (gΓ x0 c C p)| := abs_nonneg _
    nlinarith [hind1 (gΓ x0 c C p), abs_nonneg ((cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p))]
  have hKB : ∀ p : (ℚ≥0 → E d) × (ℚ≥0 → E d), |(cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p) *
      mpInc f G' Rp (β2 p.1) T' (gΓ x0 c C p)| ≤ B + B + C1 * (T' - β2 p.1) := fun p => by
    rw [abs_mul]
    have h := abs_mpInc_le (X := Rp) hB hC1 (hβT p.1) (gΓ x0 c C p)
    have h0 : 0 ≤ |mpInc f G' Rp (β2 p.1) T' (gΓ x0 c C p)| := abs_nonneg _
    nlinarith [hind1 (gΓ x0 c C p), abs_nonneg ((cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p))]
  have hC10 : 0 ≤ C1 := (abs_nonneg _).trans (hC1 (0, 0))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hintA : Integrable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
      (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p) * mpInc f G' Rp S' (β2 p.1) (gΓ x0 c C p))
      (Q ⊗ₘ K) := by
    refine Integrable.of_bound (hind.mul hmA).aestronglyMeasurable (B + B + C1 * T') (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (hKA p).trans ?_
    have : ((β2 p.1 : ℝ) - S') ≤ T' := by
      have := hβT p.1; have : (0:ℝ) ≤ S' := NNReal.coe_nonneg _
      have : (β2 p.1 : ℝ) ≤ T' := by exact_mod_cast hβT p.1
      linarith
    nlinarith
  have hintB : Integrable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
      (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p) * mpInc f G' Rp (β2 p.1) T' (gΓ x0 c C p))
      (Q ⊗ₘ K) := by
    refine Integrable.of_bound (hind.mul hmB).aestronglyMeasurable (B + B + C1 * T') (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (hKB p).trans ?_
    have : ((T' : ℝ) - β2 p.1) ≤ T' := by
      have : (0:ℝ) ≤ β2 p.1 := NNReal.coe_nonneg _
      linarith
    nlinarith
  have hstep : ∫ π, (cylr c').indicator 1 π * mpInc f G' Rp S' T' π ∂(gQ κ hκm x0 c C s Q) =
      ∫ p, (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p) * mpInc f G' Rp S' (β2 p.1) (gΓ x0 c C p)
        ∂(Q ⊗ₘ K) +
      ∫ p, (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p) * mpInc f G' Rp (β2 p.1) T' (gΓ x0 c C p)
        ∂(Q ⊗ₘ K) := by
    rw [gQ, integral_map hΓ.aemeasurable, ← integral_add hintA hintB]
    · congr 1; funext p
      rw [← mul_add, mpInc_add measurable_Rp hG'm hC1]
    · exact ((measurable_one.indicator (measurableSet_cyl c')).mul
        (measurable_mpInc measurable_Rp hf1.continuous hG'm S' T')).aestronglyMeasurable
  rw [hstep]
  have hA : ∫ p, (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C p) *
      mpInc f G' Rp S' (β2 p.1) (gΓ x0 c C p) ∂(Q ⊗ₘ K) = 0 := by
    let Z : (ℚ≥0 → E d) → ℝ := fun ζ =>
      (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) ζ * (if S' < ex x0 c C ζ then 1 else 0)
    have hZm : Measurable Z := (measurable_one.indicator (measurableSet_cyl c')).mul
      (Measurable.ite (measurableSet_lt measurable_const hρ.meas) measurable_const measurable_const)
    have hZK : ∀ ζ, |Z ζ| ≤ 1 := fun ζ => by
      simp only [Z]
      rw [abs_mul]
      have h2 : |(if S' < ex x0 c C ζ then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      nlinarith [hind1 ζ, abs_nonneg ((cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) ζ),
        abs_nonneg (if S' < ex x0 c C ζ then (1:ℝ) else 0)]
    have hcongr : (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) => (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ)
        (gΓ x0 c C p) * mpInc f G' Rp S' (β2 p.1) (gΓ x0 c C p)) =ᵐ[Q ⊗ₘ K]
        fun p => Z p.1 * mpInc f G Rp (min S' (ex x0 c C p.1)) (min T' (ex x0 c C p.1)) p.1 := by
      filter_upwards [hae] with p hp
      obtain ⟨hζ, hζ', h0, -⟩ := hp
      have hag' := glue_agree hζ hζ' h0
      have hg := glue_good hζ hζ' (ex x0 c C p.1)
      simp only [gΓ, Z]
      by_cases hsρ : S' < ex x0 c C p.1
      · simp only [hsρ, if_true, mul_one, min_eq_left hsρ.le]
        have hβ : β2 p.1 = min T' (ex x0 c C p.1) := max_eq_right (le_min hST hsρ.le)
        rw [hβ]
        congr 1
        · have : glue (ex x0 c C p.1) p.1 p.2 ∈ cylr c' ↔ p.1 ∈ cylr c' := by
            simp only [cylr, mem_ofPred_eq]
            refine forall_congr' fun i => ?_
            rw [← R_rat hg, ← R_rat hζ, hag' _ ((hcS i).trans hsρ.le)]
          by_cases h : p.1 ∈ cylr c'
          · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]; rfl
          · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.1 h'))]
        · unfold mpInc
          simp only [Rp]
          rw [hag' _ (min_le_right _ _), hag' _ hsρ.le]
          congr 1
          refine PI_congr (le_min hST hsρ.le) fun u hu1 hu2 => ?_
          have hu : u < ex x0 c C p.1 := lt_of_lt_of_le hu2 (min_le_right _ _)
          simp only [Rp]
          rw [hag' u hu.le]
          exact Lop_window hag hcr hs0 hsC hζ hu
      · simp only [hsρ, if_false, mul_zero, zero_mul]
        push Not at hsρ
        have hβ : β2 p.1 = S' := max_eq_left ((min_le_right _ _).trans hsρ)
        rw [hβ, mpInc_self, mul_zero]
    rw [integral_congr_ae hcongr]
    rw [integral_fst_compProd (h := fun ζ => Z ζ * mpInc f G Rp (min S' (ex x0 c C ζ))
      (min T' (ex x0 c C ζ)) ζ)]
    · refine opt_stop hQ.good hf1.continuous hGm hB hCg (mpf_of_mpc (hreg.sh s) hQ.good hQ.mpc hf1 hf2)
        (isRule_min (isRule_const S') hρ) (isRule_min (isRule_const T') hρ)
        (fun ζ => min_le_min hST le_rfl) (fun ζ => min_le_left _ _) hZm hZK fun t => ⟨Z, hZm, ?_⟩
      intro π hπ hlt
      simp only [Z]
      rcases lt_or_ge S' t with hSt | htS
      · rw [cyl_st hcS hSt hπ]
        congr 1
        by_cases hρt : ex x0 c C π < t
        · rw [hρ.st_eq hπ hρt.le]
        · push Not at hρt
          have h1 : t ≤ ex x0 c C (st t π) := hρ.ge_of_agree hπ (st_good hπ t)
            (fun u hu => by rw [R_st hπ, min_eq_left hu]) hρt
          simp [lt_of_lt_of_le hSt hρt, lt_of_lt_of_le hSt h1]
      · have hρt : ex x0 c C π < t := by
          by_contra hcon; push Not at hcon
          have : t ≤ min S' (ex x0 c C π) := le_min htS hcon
          exact absurd hlt (not_lt.2 this)
        have e := hρ.st_eq hπ hρt.le
        have h1 : ¬ S' < ex x0 c C π := not_lt.2 (hρt.le.trans htS)
        have h2 : ¬ S' < ex x0 c C (st t π) := by rw [e]; exact h1
        simp [h1, h2]
    · exact (hZm.mul (measurable_mpInc_var measurable_Rp hf1.continuous hGm hCg
        (measurable_const.min hρ.meas) (measurable_const.min hρ.meas))).aestronglyMeasurable
  rw [hA, zero_add]
  rw [Measure.integral_compProd hintB]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hQ.good] with ζ hζ
  show ∫ ζ', (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (gΓ x0 c C (ζ, ζ')) *
      mpInc f G' Rp (β2 ζ) T' (gΓ x0 c C (ζ, ζ')) ∂(κ (s + ex x0 c C ζ, R ζ (ex x0 c C ζ))) = 0
  have hs := hκs (s + ex x0 c C ζ) (R ζ (ex x0 c C ζ))
  have := hs.prob
  by_cases hTρ : T' ≤ ex x0 c C ζ
  · have hβ : β2 ζ = T' := by simp only [β2]; rw [min_eq_left hTρ, max_eq_right hST]
    simp [hβ, mpInc_self]
  push Not at hTρ
  have hβ : β2 ζ = max S' (ex x0 c C ζ) := by simp only [β2]; rw [min_eq_right hTρ.le]
  have hρβ : ex x0 c C ζ ≤ β2 ζ := hβ ▸ le_max_right _ _
  obtain ⟨C2, -, hC2⟩ := (hwr.sh (s + ex x0 c C ζ)).bound hf1 hf2
  have hmpf := mpf_of_mpc (hwr.sh (s + ex x0 c C ζ)) hs.good hs.mpc hf1 hf2
  let A : Set (ℚ≥0 → E d) := {ζ' | ∀ i, (if (c'.2.1 i : ℝ≥0) < ex x0 c C ζ then ζ (c'.2.1 i)
      else Rp ((c'.2.1 i : ℝ≥0) - ex x0 c C ζ) ζ') ∈ bs d (c'.2.2 i)}
  have hAm : MeasurableSet[Fil Rp (β2 ζ - ex x0 c C ζ)] A := by
    have : A = ⋂ i, {ζ' | (if (c'.2.1 i : ℝ≥0) < ex x0 c C ζ then ζ (c'.2.1 i)
        else Rp ((c'.2.1 i : ℝ≥0) - ex x0 c C ζ) ζ') ∈ bs d (c'.2.2 i)} := by ext; simp [A]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : (c'.2.1 i : ℝ≥0) < ex x0 c C ζ
    · simp only [hi, if_true]; exact MeasurableSet.const _
    · simp only [hi, if_false]
      exact measurableSet_Fil Rp (tsub_le_tsub_right ((hcS i).trans (hSβ ζ)) _)
        (isOpen_bs _).measurableSet
  have h0 := setIntegral_mpInc measurable_Rp hf1.continuous ((hwr.sh (s + ex x0 c C ζ)).meas hf1) hB hC2
    hmpf (tsub_le_tsub_right (hβT ζ) (ex x0 c C ζ)) A hAm
  rw [← h0, ← integral_indicator (Fil_le measurable_Rp _ A hAm)]
  refine integral_congr_ae ?_
  have hi0 : ∀ᵐ ζ' ∂(κ (s + ex x0 c C ζ, R ζ (ex x0 c C ζ))), R ζ' 0 = R ζ (ex x0 c C ζ) := by
    have h := (init_iff _).1 hs.init
    rw [ae_iff]; simpa [Rp] using h
  filter_upwards [hs.good, hi0] with ζ' hζ' h0'
  have hg := glue_good hζ hζ' (ex x0 c C ζ)
  have hsh := mpInc_shift (a := a') (b := b') (ν := ν') (f := f) (s := s) (ρ := ex x0 c C ζ)
    (glue_after (ρ := ex x0 c C) hζ hζ' h0') (β2 ζ - ex x0 c C ζ) (T' - ex x0 c C ζ)
  rw [tsub_add_cancel_of_le hρβ, tsub_add_cancel_of_le hTρ.le] at hsh
  have hmem : glue (ex x0 c C ζ) ζ ζ' ∈ cylr c' ↔ ζ' ∈ A := by
    simp only [cylr, A, mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    rw [← R_rat hg, R_glue hζ hζ']
    by_cases hi : (c'.2.1 i : ℝ≥0) < ex x0 c C ζ
    · simp [hi, R_rat hζ]
    · simp [hi, Rp]
  show (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (glue (ex x0 c C ζ) ζ ζ') *
      mpInc f G' Rp (β2 ζ) T' (glue (ex x0 c C ζ) ζ ζ') = _
  rw [show mpInc f G' Rp (β2 ζ) T' (glue (ex x0 c C ζ) ζ ζ') = _ from hsh.symm]
  by_cases h : ζ' ∈ A
  · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]; simp
  · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h]; simp
include hreg hwr hκs hag hcr hs0 hsC in
theorem gQ_sol (hQ : SolL a b ν s x Q) : SolL a' b' ν' s x (gQ κ hκm x0 c C s Q) := by
  have := hQ.prob
  have := gK_markov hκm (x0 := x0) (c := c) (C := C) (s := s) hκs
  have hΓ := measurable_gΓ (d := d) (x0 := x0) (c := c) (C := C)
  have hae := gQ_ae (x0 := x0) (c := c) (C := C) hκm hκs hQ
  have hprob : IsProbabilityMeasure (gQ κ hκm x0 c C s Q) :=
    Measure.isProbabilityMeasure_map hΓ.aemeasurable
  refine ⟨hprob, ?_, ?_, fun k s' t' c' hst hc => gQ_mpc1 hreg hwr hκm hκs hag hcr hs0 hsC hQ k s' t' c' hst hc⟩
  · exact (ae_map_iff hΓ.aemeasurable measurableSet_Good).2
      (hae.mono fun p hp => glue_good hp.1 hp.2.1 _)
  · rw [init_iff]
    have h1 : ∀ᵐ π ∂(gQ κ hκm x0 c C s Q), Rp 0 π = x :=
      (ae_map_iff hΓ.aemeasurable (measurableSet_eq_fun (measurable_Rp_apply 0) measurable_const)).2
        (hae.mono fun p hp => by
          simp only [Rp, gΓ]
          rw [glue_agree (ρ := ex x0 c C) hp.1 hp.2.1 hp.2.2.1 0 zero_le]
          exact hp.2.2.2)
    exact ae_iff.1 h1
include hreg hwr hκm hκs hag hcr hs0 hsC in
theorem claim (hκu : ∀ L, SolL a' b' ν' s x L → L = κ (s, x)) (hQ : SolL a b ν s x Q) :
    Q.map (fun ζ => st (ex x0 c C ζ) ζ) = (κ (s, x)).map (fun ζ => st (ex x0 c C ζ) ζ) := by
  have := hQ.prob
  have := gK_markov hκm (x0 := x0) (c := c) (C := C) (s := s) hκs
  have hΓ := measurable_gΓ (d := d) (x0 := x0) (c := c) (C := C)
  have hae := gQ_ae (x0 := x0) (c := c) (C := C) hκm hκs hQ
  have hsol := gQ_sol hreg hwr hκm hκs hag hcr hs0 hsC hQ
  rw [← hκu _ hsol]
  have hst : Measurable (fun ζ : ℚ≥0 → E d => st (ex x0 c C ζ) ζ) := by
    have := (measurable_st (d := d)).comp ((measurable_ex' (x0 := x0) (c := c) C).prodMk measurable_id)
    exact this
  rw [gQ, Measure.map_map hst hΓ]
  have e : (fun ζ : ℚ≥0 → E d => st (ex x0 c C ζ) ζ) ∘ gΓ x0 c C =ᵐ[Q ⊗ₘ gK κ hκm x0 c C s]
      (fun ζ : ℚ≥0 → E d => st (ex x0 c C ζ) ζ) ∘ Prod.fst :=
    hae.mono fun p hp => glue_st (isRule_ex C) hp.1 hp.2.1 hp.2.2.1
  rw [Measure.map_congr e, ← Measure.map_map hst measurable_fst]
  rw [show (Q ⊗ₘ gK κ hκm x0 c C s).map Prod.fst = Q from Measure.fst_compProd Q _]
end glue2
end LevyJL
end


