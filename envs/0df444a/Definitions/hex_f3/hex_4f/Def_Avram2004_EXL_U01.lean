-- Prove2me | Definitions.hex_f3.hex_4f.Def_Avram2004_EXL_U01
-- name    : Avram2004_EXL_U01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:47:27.790747+00:00
-- url     : https://prove2.me/theorems/f34fefa0-181f-57a9-8fb1-c4e319568b36
-- title:
--   Spectrally negative Lévy library, unit 01
-- statement:
--   Unit 01 of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Mathlib
import Definitions.hex_c2.hex_e3.Def_Avram2004_Shared_IsSNLevy
import Definitions.hex_ac.hex_2e.Def_Avram2004_Shared_Standing
import Definitions.hex_73.hex_33.Def_Avram2004_Shared_scaleFun
import Definitions.hex_d7.hex_32.Def_Avram2004_Shared_tiltedScale
import Definitions.hex_5e.hex_4b.Def_Avram2004_Shared_reflected
import Definitions.hex_2e.hex_64.Def_Avram2004_Shared_esscher
import Definitions.hex_71.hex_ae.Def_Avram2004_Canadized_canadizedProblem

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Avram2004.Markov92562e40

lemma indep_sup_chain {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mA mB G H : MeasurableSpace Ω} (hAm : mA ≤ m) (hBm : mB ≤ m) (hGm : G ≤ m)
    (hA : Indep mA G μ) (hB : Indep mB H μ) (hAH : mA ≤ H) (hGH : G ≤ H) :
    Indep (mA ⊔ mB) G μ := by
  let p : Set (Set Ω) := {s | ∃ a b, MeasurableSet[mA] a ∧ MeasurableSet[mB] b ∧ s = a ∩ b}
  have hp : IsPiSystem p := by
    rintro _ ⟨a1, b1, ha1, hb1, rfl⟩ _ ⟨a2, b2, ha2, hb2, rfl⟩ _
    exact ⟨a1 ∩ a2, b1 ∩ b2, ha1.inter ha2, hb1.inter hb2, by ext; simp only [Set.mem_inter_iff]; tauto⟩
  have hgen : mA ⊔ mB = MeasurableSpace.generateFrom p := by
    apply le_antisymm
    · refine sup_le (fun a ha => MeasurableSpace.measurableSet_generateFrom
        ⟨a, Set.univ, ha, MeasurableSet.univ, by simp⟩) (fun b hb =>
        MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, b, MeasurableSet.univ, hb, by simp⟩)
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨a, b, ha, hb, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : mA ≤ mA ⊔ mB) a ha)
        ((le_sup_right : mB ≤ mA ⊔ mB) b hb)
  have hAi := (Indep_iff _ _ _).1 hA
  have hBi := (Indep_iff _ _ _).1 hB
  refine IndepSets.indep (sup_le hAm hBm) hGm hp (@MeasurableSpace.isPiSystem_measurableSet Ω G)
    hgen (@MeasurableSpace.generateFrom_measurableSet Ω G).symm ?_
  rw [IndepSets_iff]
  rintro _ g ⟨a, b, ha, hb, rfl⟩ hg
  have hag : MeasurableSet[H] (a ∩ g) := (hAH a ha).inter (hGH g hg)
  have h1 := hBi b (a ∩ g) hb hag
  have h2 := hAi a g ha hg
  have h3 := hBi b a hb (hAH a ha)
  calc μ (a ∩ b ∩ g) = μ (b ∩ (a ∩ g)) := by
        congr 1; ext; simp only [Set.mem_inter_iff]; tauto
    _ = μ b * (μ a * μ g) := by rw [h1, h2]
    _ = μ (a ∩ b) * μ g := by
        rw [show a ∩ b = b ∩ a from Set.inter_comm a b, h3]; ring

def incAlg {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (F : Finset ℝ≥0) : MeasurableSpace Ω :=
  ⨆ u ∈ F, MeasurableSpace.comap (fun ω => X (s + u) ω - X s ω) (inferInstance : MeasurableSpace ℝ)

lemma incAlg_mono {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : Monotone (incAlg X s) := by
  intro F G hFG
  exact biSup_mono (fun u hu => hFG hu)

lemma incAlg_le {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (hX : Adapted 𝓕 X) (s b : ℝ≥0) (F : Finset ℝ≥0) (hF : ∀ u ∈ F, u ≤ b) :
    incAlg X s F ≤ 𝓕 (s + b) := by
  refine iSup₂_le fun u hu => ?_
  have hmeas : Measurable[𝓕 (s + b)] (fun ω => X (s + u) ω - X s ω) := by
    have h1 : Measurable[𝓕 (s + b)] (X (s + u)) :=
      (hX (s + u)).mono (𝓕.mono (add_le_add le_rfl (hF u hu))) le_rfl
    have h2 : Measurable[𝓕 (s + b)] (X s) :=
      (hX s).mono (𝓕.mono (le_add_of_nonneg_right (zero_le (a := b)))) le_rfl
    exact h1.sub h2
  exact hmeas.comap_le

lemma incAlg_le_ambient {Ω : Type*} {m : MeasurableSpace Ω} (X : ℝ≥0 → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t)) (s : ℝ≥0) (F : Finset ℝ≥0) : incAlg X s F ≤ m := by
  refine iSup₂_le fun u _ => ?_
  exact ((hXm (s + u)).sub (hXm s)).comap_le

lemma indep_incAlg_past {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (s : ℝ≥0) (F : Finset ℝ≥0) : Indep (incAlg X s F) (𝓕 s) P := by
  have hXm := hX.isSNLevy.measurable
  induction F using Finset.induction_on_max with
  | empty =>
    have : incAlg X s ∅ = ⊥ := by simp [incAlg]
    rw [this]; exact indep_bot_left _
  | insert a F hlt ih =>
    rcases F.eq_empty_or_nonempty with hF | hF
    · subst hF
      have : incAlg X s (insert a ∅) = MeasurableSpace.comap (fun ω => X (s + a) ω - X s ω)
          (inferInstance : MeasurableSpace ℝ) := by simp [incAlg]
      rw [this]; exact hX.indep_past s a
    · set b := F.max' hF with hbdef
      have hbF : b ∈ F := F.max'_mem hF
      have hba : b ≤ a := (hlt b hbF).le
      have hFb : ∀ u ∈ F, u ≤ b := fun u hu => F.le_max' u hu

      let D : Ω → ℝ := fun ω => X ((s + b) + (a - b)) ω - X (s + b) ω
      have hD := hX.indep_past (s + b) (a - b)
      have hsab : s + b + (a - b) = s + a := by
        rw [add_assoc, add_tsub_cancel_of_le hba]
      have hchain : Indep (incAlg X s F ⊔ MeasurableSpace.comap D (inferInstance : MeasurableSpace ℝ))
          (𝓕 s) P :=
        indep_sup_chain (incAlg_le_ambient X hXm s F)
          (((hXm _).sub (hXm _)).comap_le) (𝓕.le s) ih hD
          (incAlg_le 𝓕 X hX.adapted s b F hFb)
          (𝓕.mono (le_add_of_nonneg_right (zero_le (a := b))))
      refine indep_of_indep_of_le_left hchain ?_

      refine iSup₂_le fun u hu => ?_
      rcases Finset.mem_insert.1 hu with rfl | hu
      ·
        have hbm : Measurable[incAlg X s F ⊔ MeasurableSpace.comap D (inferInstance : MeasurableSpace ℝ)]
            (fun ω => X (s + b) ω - X s ω) := by
          have : Measurable[incAlg X s F] (fun ω => X (s + b) ω - X s ω) := by
            rw [measurable_iff_comap_le]
            exact le_iSup₂ (f := fun u (_ : u ∈ F) => MeasurableSpace.comap
              (fun ω => X (s + u) ω - X s ω) (inferInstance : MeasurableSpace ℝ)) b hbF
          exact this.mono le_sup_left le_rfl
        have hDm : Measurable[incAlg X s F ⊔ MeasurableSpace.comap D (inferInstance : MeasurableSpace ℝ)]
            D := (comap_measurable D).mono le_sup_right le_rfl
        have heq : (fun ω => X (s + u) ω - X s ω) = fun ω => D ω + (X (s + b) ω - X s ω) := by
          funext ω; simp only [D, hsab]; ring
        rw [← measurable_iff_comap_le, heq]
        exact hDm.add hbm
      · exact le_sup_of_le_left (le_iSup₂ (f := fun u (_ : u ∈ F) => MeasurableSpace.comap
          (fun ω => X (s + u) ω - X s ω) (inferInstance : MeasurableSpace ℝ)) u hu)

theorem indep_postIncrements_past {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (s : ℝ≥0) :
    Indep (⨆ u, MeasurableSpace.comap (fun ω => X (s + u) ω - X s ω)
      (inferInstance : MeasurableSpace ℝ)) (𝓕 s) P := by
  have h : (⨆ u, MeasurableSpace.comap (fun ω => X (s + u) ω - X s ω)
      (inferInstance : MeasurableSpace ℝ)) = ⨆ F : Finset ℝ≥0, incAlg X s F := by
    rw [iSup_eq_iSup_finset]; rfl
  rw [h]
  exact indep_iSup_of_directed_le (fun F => indep_incAlg_past 𝓕 P X hX s F)
    (fun F => incAlg_le_ambient X hX.isSNLevy.measurable s F) (𝓕.le s)
    (incAlg_mono X s).directed_le

lemma identDistrib_incVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (s : ℝ≥0) (n : ℕ) (t : Fin (n + 1) → ℝ≥0)
    (ht : Monotone t) :
    IdentDistrib (fun ω (i : Fin n) => X (s + t i.succ) ω - X (s + t i.castSucc) ω)
      (fun ω (i : Fin n) => X (t i.succ) ω - X (t i.castSucc) ω) P P := by
  have hst : Monotone (fun i => s + t i) := fun i j hij => add_le_add le_rfl (ht hij)
  refine IdentDistrib.pi (X := fun (i : Fin n) ω => X (s + t i.succ) ω - X (s + t i.castSucc) ω)
    (Y := fun (i : Fin n) ω => X (t i.succ) ω - X (t i.castSucc) ω) (fun i => ?_)
    (hX.indep_increments n (fun i => s + t i) hst) (hX.indep_increments n t ht)
  have hle : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have h1 := hX.stationary_increments (s + t i.castSucc) (t i.succ - t i.castSucc)
  have h2 := hX.stationary_increments (t i.castSucc) (t i.succ - t i.castSucc)
  rw [add_assoc, add_tsub_cancel_of_le hle] at h1
  rw [add_tsub_cancel_of_le hle] at h2
  exact h1.trans h2.symm

lemma telescope_fin (n : ℕ) (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    f i - f 0 = ∑ k ∈ Finset.range i.val,
      (if h : k < n then f (Fin.succ ⟨k, h⟩) - f (Fin.castSucc ⟨k, h⟩) else 0) := by
  let g : ℕ → ℝ := fun k => if h : k < n + 1 then f ⟨k, h⟩ else 0
  have hsum : ∑ k ∈ Finset.range i.val,
      (if h : k < n then f (Fin.succ ⟨k, h⟩) - f (Fin.castSucc ⟨k, h⟩) else 0)
      = ∑ k ∈ Finset.range i.val, (g (k + 1) - g k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := by
      have := Finset.mem_range.1 hk; have := i.isLt; omega
    simp only [g, dif_pos hk', dif_pos (show k + 1 < n + 1 by omega),
      dif_pos (show k < n + 1 by omega)]
    try rfl
  rw [hsum, Finset.sum_range_sub]
  simp only [g, dif_pos i.isLt, dif_pos (show 0 < n + 1 by omega)]
  try rfl

lemma measurable_partialSum (n : ℕ) :
    Measurable (fun (v : Fin n → ℝ) (i : Fin (n + 1)) =>
      ∑ k ∈ Finset.range i.val, (if h : k < n then v ⟨k, h⟩ else 0)) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Finset.measurable_sum _ fun k _ => ?_
  by_cases h : k < n
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

lemma identDistrib_fdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (s : ℝ≥0) (n : ℕ) (t : Fin (n + 1) → ℝ≥0)
    (ht : Monotone t) :
    IdentDistrib (fun ω (i : Fin (n + 1)) => X (s + t i) ω - X (s + t 0) ω)
      (fun ω (i : Fin (n + 1)) => X (t i) ω - X (t 0) ω) P P := by
  have h := (identDistrib_incVec P X hX s n t ht).comp (measurable_partialSum n)
  have e1 : (fun ω (i : Fin (n + 1)) => X (s + t i) ω - X (s + t 0) ω) =
      (fun (v : Fin n → ℝ) (i : Fin (n + 1)) =>
        ∑ k ∈ Finset.range i.val, (if h : k < n then v ⟨k, h⟩ else 0)) ∘
      (fun ω (i : Fin n) => X (s + t i.succ) ω - X (s + t i.castSucc) ω) := by
    funext ω i
    simp only [Function.comp]
    rw [telescope_fin n (fun j => X (s + t j) ω) i]
  have e2 : (fun ω (i : Fin (n + 1)) => X (t i) ω - X (t 0) ω) =
      (fun (v : Fin n → ℝ) (i : Fin (n + 1)) =>
        ∑ k ∈ Finset.range i.val, (if h : k < n then v ⟨k, h⟩ else 0)) ∘
      (fun ω (i : Fin n) => X (t i.succ) ω - X (t i.castSucc) ω) := by
    funext ω i
    simp only [Function.comp]
    rw [telescope_fin n (fun j => X (t j) ω) i]
  rw [e1, e2]; exact h

theorem identDistrib_postIncrements {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (s : ℝ≥0) :
    IdentDistrib (fun ω (u : ℝ≥0) => X (s + u) ω - X s ω) (fun ω (u : ℝ≥0) => X u ω) P P := by
  have hXm := hX.measurable
  refine (identDistrib_iff_forall_finset_identDistrib
    (X := fun u ω => X (s + u) ω - X s ω) (Y := X)
    (measurable_pi_lambda _ fun u => (hXm _).sub (hXm _)).aemeasurable
    (measurable_pi_lambda _ fun u => hXm u).aemeasurable).2 fun I => ?_
  set k := I.card
  let e := I.orderIsoOfFin (rfl : I.card = k)
  let t : Fin (k + 1) → ℝ≥0 := Fin.cons 0 (fun j => ((e j : I) : ℝ≥0))
  have ht : Monotone t := by
    intro i j hij
    induction i using Fin.cases with
    | zero => simp only [t, Fin.cons_zero]; exact zero_le (a := t j)
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i'))
      | succ j' =>
        simp only [t, Fin.cons_succ]
        exact Subtype.coe_le_coe.2 (e.monotone (Fin.succ_le_succ_iff.1 hij))
  have h := (identDistrib_fdd P X hX s k t ht).comp
    (u := fun (w : Fin (k + 1) → ℝ) (u : I) => w (e.symm u).succ)
    (measurable_pi_lambda _ fun u => measurable_pi_apply _)
  have ht0 : t 0 = 0 := rfl
  have hte : ∀ u : I, t (e.symm u).succ = (u : ℝ≥0) := by
    intro u; simp only [t, Fin.cons_succ, OrderIso.apply_symm_apply]
  convert h using 1
  · funext ω u; simp only [Function.comp, Finset.restrict, hte, ht0, add_zero]
  · funext ω u; simp only [Function.comp, Finset.restrict, hte, ht0, hX.start_zero, sub_zero]

def postPath {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ :=
  fun u => X (d + u) ω - X d ω

lemma measurable_postPath {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t)) (d : ℝ≥0) : Measurable (postPath X d) :=
  measurable_pi_lambda _ fun u => (hXm _).sub (hXm _)

lemma measurable_postPath_post {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) :
    Measurable[⨆ u, MeasurableSpace.comap (fun ω => X (d + u) ω - X d ω)
      (inferInstance : MeasurableSpace ℝ)] (postPath X d) := by
  letI : MeasurableSpace Ω := ⨆ u, MeasurableSpace.comap (fun ω => X (d + u) ω - X d ω)
    (inferInstance : MeasurableSpace ℝ)
  refine measurable_pi_lambda _ fun u => ?_
  rw [measurable_iff_comap_le]
  exact le_iSup (fun u => MeasurableSpace.comap (fun ω => X (d + u) ω - X d ω)
    (inferInstance : MeasurableSpace ℝ)) u

lemma measurableSet_inter_eq {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → ℝ≥0) (hτc : (Set.range τ).Countable) (A : Set Ω)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t})) (d : ℝ≥0) :
    MeasurableSet[𝓕 d] (A ∩ {ω | τ ω = d}) := by
  have heq : A ∩ {ω | τ ω = d} = (A ∩ {ω | τ ω ≤ d}) \
      ⋃ d' ∈ {d' ∈ Set.range τ | d' < d}, (A ∩ {ω | τ ω ≤ d'}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, exists_prop,
      Set.mem_range, not_exists, not_and]
    constructor
    · rintro ⟨hA, rfl⟩
      refine ⟨⟨hA, le_rfl⟩, fun x hx _ hle => absurd hle (not_le.2 hx.2)⟩
    · rintro ⟨⟨hA, hle⟩, hno⟩
      refine ⟨hA, le_antisymm hle (not_lt.1 fun hlt => hno (τ ω) ⟨⟨ω, rfl⟩, hlt⟩ hA le_rfl)⟩
  rw [heq]
  refine (hA d).diff (MeasurableSet.biUnion (hτc.mono fun x hx => hx.1) fun d' hd' => ?_)
  exact 𝓕.mono hd'.2.le _ (hA d')

theorem strongMarkov_countable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → ℝ≥0) (hτc : (Set.range τ).Countable) (A : Set Ω)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t})) (B : Set (ℝ≥0 → ℝ)) (hB : MeasurableSet B) :
    P (A ∩ {ω | (fun u => X (τ ω + u) ω - X (τ ω) ω) ∈ B}) =
      P A * P {ω | (fun u => X u ω) ∈ B} := by
  have hXm := hX.isSNLevy.measurable
  have hAd := measurableSet_inter_eq 𝓕 τ hτc A hA
  have hAm : ∀ d, MeasurableSet (A ∩ {ω | τ ω = d}) := fun d => 𝓕.le d _ (hAd d)

  have hlaw : ∀ d, P (postPath X d ⁻¹' B) = P {ω | (fun u => X u ω) ∈ B} := by
    intro d
    exact (identDistrib_postIncrements P X hX.isSNLevy d).measure_mem_eq hB

  have hind : ∀ d, P (A ∩ {ω | τ ω = d} ∩ postPath X d ⁻¹' B) =
      P (A ∩ {ω | τ ω = d}) * P (postPath X d ⁻¹' B) := by
    intro d
    have h := (Indep_iff _ _ _).1 (indep_postIncrements_past 𝓕 P X hX d)
      (postPath X d ⁻¹' B) (A ∩ {ω | τ ω = d}) (measurable_postPath_post X d hB) (hAd d)
    rw [Set.inter_comm, h, mul_comm]
  have hsplit : ∀ C : Set Ω, (∀ d, MeasurableSet (C ∩ {ω | τ ω = d})) →
      P C = ∑' d : Set.range τ, P (C ∩ {ω | τ ω = d}) := by
    intro C hC
    have hU : C = ⋃ d ∈ Set.range τ, C ∩ {ω | τ ω = d} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range,
        exists_prop]
      exact ⟨fun h => ⟨τ ω, ⟨ω, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    conv_lhs => rw [hU]
    refine measure_biUnion hτc ?_ fun d _ => hC d
    intro d₁ _ d₂ _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    exact h1.2.symm.trans h2.2
  have hC : ∀ d, MeasurableSet ((A ∩ {ω | (fun u => X (τ ω + u) ω - X (τ ω) ω) ∈ B}) ∩
      {ω | τ ω = d}) := by
    intro d
    have : (A ∩ {ω | (fun u => X (τ ω + u) ω - X (τ ω) ω) ∈ B}) ∩ {ω | τ ω = d} =
        A ∩ {ω | τ ω = d} ∩ postPath X d ⁻¹' B := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, postPath]
      constructor
      · rintro ⟨⟨hA, hB⟩, rfl⟩; exact ⟨⟨hA, rfl⟩, hB⟩
      · rintro ⟨⟨hA, rfl⟩, hB⟩; exact ⟨⟨hA, hB⟩, rfl⟩
    rw [this]; exact (hAm d).inter (measurable_postPath X hXm d hB)
  rw [hsplit _ hC, hsplit A hAm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ⟨d, _⟩ => ?_
  have : (A ∩ {ω | (fun u => X (τ ω + u) ω - X (τ ω) ω) ∈ B}) ∩ {ω | τ ω = d} =
      A ∩ {ω | τ ω = d} ∩ postPath X d ⁻¹' B := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, postPath]
    constructor
    · rintro ⟨⟨hA, hB⟩, rfl⟩; exact ⟨⟨hA, rfl⟩, hB⟩
    · rintro ⟨⟨hA, rfl⟩, hB⟩; exact ⟨⟨hA, hB⟩, rfl⟩
  simp only
  rw [this, hind d, hlaw d]

noncomputable def dyad {Ω : Type*} (n : ℕ) (τ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (⌈τ ω * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n

lemma le_dyad {Ω : Type*} (n : ℕ) (τ : Ω → ℝ≥0) (ω : Ω) : τ ω ≤ dyad n τ ω := by
  unfold dyad; rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _

lemma dyad_le {Ω : Type*} (n : ℕ) (τ : Ω → ℝ≥0) (ω : Ω) : dyad n τ ω ≤ τ ω + (1 / 2) ^ n := by
  unfold dyad
  rw [div_le_iff₀ (by positivity), add_mul, div_pow, one_pow, one_div,
    inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (zero_le (a := τ ω * 2 ^ n))).le

lemma dyad_range_countable {Ω : Type*} (n : ℕ) (τ : Ω → ℝ≥0) : (Set.range (dyad n τ)).Countable := by
  refine (Set.countable_range (fun k : ℕ => (k : ℝ≥0) / 2 ^ n)).mono ?_
  rintro _ ⟨ω, rfl⟩; exact ⟨_, rfl⟩

lemma floor_dyad_le (n : ℕ) (t : ℝ≥0) : (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n ≤ t := by
  rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (zero_le (a := t * 2 ^ n))

lemma dyad_le_iff {Ω : Type*} (n : ℕ) (τ : Ω → ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    dyad n τ ω ≤ t ↔ τ ω ≤ (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n := by
  unfold dyad
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor
  · intro h
    have : ⌈τ ω * 2 ^ n⌉₊ ≤ ⌊t * 2 ^ n⌋₊ := Nat.le_floor h
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  · intro h
    have : ⌈τ ω * 2 ^ n⌉₊ ≤ ⌊t * 2 ^ n⌋₊ := Nat.ceil_le.2 h
    exact (by exact_mod_cast this : (⌈τ ω * 2 ^ n⌉₊ : ℝ≥0) ≤ ⌊t * 2 ^ n⌋₊).trans
      (Nat.floor_le (zero_le (a := t * 2 ^ n)))

lemma dyad_event {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (τ : Ω → ℝ≥0)
    (A : Set Ω) (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t})) (n : ℕ) :
    ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | dyad n τ ω ≤ t}) := by
  intro t
  have : A ∩ {ω | dyad n τ ω ≤ t} = A ∩ {ω | τ ω ≤ (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, dyad_le_iff]
  rw [this]; exact 𝓕.mono (floor_dyad_le n t) _ (hA _)

lemma tendsto_dyad {Ω : Type*} (τ : Ω → ℝ≥0) (ω : Ω) :
    Filter.Tendsto (fun n => dyad n τ ω) Filter.atTop (nhdsWithin (τ ω) (Set.Ici (τ ω))) := by
  have hp : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ≥0)) ^ n) Filter.atTop (nhds 0) := by
    rw [← NNReal.tendsto_coe]; push_cast
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Filter.Tendsto (fun n : ℕ => τ ω + (1 / 2 : ℝ≥0) ^ n) Filter.atTop (nhds (τ ω)) := by
    simpa using (tendsto_const_nhds (x := τ ω)).add hp
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => le_dyad n τ ω⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (le_dyad · τ ω)
    (dyad_le · τ ω)

lemma tendsto_post_dyad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (τ : Ω → ℝ≥0) (ω : Ω) (u : ℝ≥0) :
    Filter.Tendsto (fun n => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω) Filter.atTop
      (nhds (X (τ ω + u) ω - X (τ ω) ω)) := by
  have hc : ∀ r, Filter.Tendsto (fun n => X (dyad n τ ω + r) ω) Filter.atTop
      (nhds (X (τ ω + r) ω)) := by
    intro r
    have h1 : Filter.Tendsto (fun n => dyad n τ ω + r) Filter.atTop
        (nhdsWithin (τ ω + r) (Set.Ici (τ ω + r))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n =>
        add_le_add (le_dyad n τ ω) le_rfl⟩
      exact (tendsto_nhdsWithin_iff.1 (tendsto_dyad τ ω)).1.add tendsto_const_nhds
    exact (hX.right_continuous ω (τ ω + r)).tendsto.comp h1
  have h0 := hc 0
  simp only [add_zero] at h0
  exact (hc u).sub h0

lemma measurable_post_dyad {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t)) (τ : Ω → ℝ≥0) (hτ : Measurable τ) (n : ℕ) (u : ℝ≥0) :
    Measurable (fun ω => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω) := by
  have hk : Measurable (fun ω => ⌈τ ω * 2 ^ n⌉₊) :=
    Nat.measurable_ceil.comp (hτ.mul_const _)
  have hF : Measurable (fun p : ℕ × Ω =>
      X ((p.1 : ℝ≥0) / 2 ^ n + u) p.2 - X ((p.1 : ℝ≥0) / 2 ^ n) p.2) :=
    measurable_from_prod_countable_right fun j => by
      dsimp only
      exact Measurable.sub (hXm _) (hXm _)
  have heq : (fun ω => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω) =
      (fun p : ℕ × Ω => X ((p.1 : ℝ≥0) / 2 ^ n + u) p.2 - X ((p.1 : ℝ≥0) / 2 ^ n) p.2) ∘
        (fun ω => (⌈τ ω * 2 ^ n⌉₊, ω)) := by
    funext ω; simp only [Function.comp, dyad]
  rw [heq]
  exact hF.comp (hk.prodMk measurable_id)

lemma map_restrict_countable {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → ℝ≥0) (hτc : (Set.range τ).Countable) (A : Set Ω)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t}))
    (hZ : Measurable (fun ω (u : ℝ≥0) => X (τ ω + u) ω - X (τ ω) ω)) :
    (P.restrict A).map (fun ω (u : ℝ≥0) => X (τ ω + u) ω - X (τ ω) ω) =
      P A • P.map (fun ω (u : ℝ≥0) => X u ω) := by
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hX.isSNLevy.measurable u
  ext B hB
  rw [Measure.map_apply hZ hB, Measure.smul_apply, Measure.map_apply hXp hB, smul_eq_mul,
    Measure.restrict_apply' ?_]
  · rw [Set.inter_comm]; exact strongMarkov_countable 𝓕 P X hX τ hτc A hA B hB
  · have hAd := measurableSet_inter_eq 𝓕 τ hτc A hA
    have hU : A = ⋃ d ∈ Set.range τ, A ∩ {ω | τ ω = d} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range,
        exists_prop]
      exact ⟨fun h => ⟨τ ω, ⟨ω, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    rw [hU]; exact MeasurableSet.biUnion hτc fun d _ => 𝓕.le d _ (hAd d)

lemma measurable_post {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (τ : Ω → ℝ≥0) (hτ : Measurable τ) :
    Measurable (fun ω (u : ℝ≥0) => X (τ ω + u) ω - X (τ ω) ω) := by
  refine measurable_pi_lambda _ fun u => ?_
  exact measurable_of_tendsto_metrizable
    (fun n => measurable_post_dyad X hX.measurable τ hτ n u)
    (tendsto_pi_nhds.2 fun ω => tendsto_post_dyad hX τ ω u)

lemma map_restrict_fdd {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → ℝ≥0) (hτ : Measurable τ) (A : Set Ω)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t})) (I : Finset ℝ≥0) :
    (P.restrict A).map (fun ω => I.restrict (fun u => X (τ ω + u) ω - X (τ ω) ω)) =
      (P A).toNNReal • P.map (fun ω => I.restrict (fun u => X u ω)) := by
  have hXL := hX.isSNLevy
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) := measurable_pi_lambda _ fun u => hXL.measurable u
  have hcoe : ((P A).toNNReal : ℝ≥0∞) = P A := ENNReal.coe_toNNReal (measure_ne_top P A)
  have hsm : ∀ μ : Measure (I → ℝ), (P A).toNNReal • μ = P A • μ := fun μ => by
    ext s hs
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, hcoe, smul_eq_mul]

  have hn : ∀ n : ℕ, (P.restrict A).map
      (fun ω => I.restrict (fun u => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω)) =
      (P A).toNNReal • P.map (fun ω => I.restrict (fun u => X u ω)) := by
    intro n
    have hZ : Measurable (fun ω (u : ℝ≥0) => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω) :=
      measurable_pi_lambda _ fun u => measurable_post_dyad X hXL.measurable τ hτ n u
    have h := map_restrict_countable 𝓕 P X hX (dyad n τ) (dyad_range_countable n τ) A
      (dyad_event 𝓕 τ A hA n) hZ
    have h2 := congrArg (Measure.map I.restrict) h
    rw [Measure.map_map (Finset.measurable_restrict _) hZ, Measure.map_smul,
      Measure.map_map (Finset.measurable_restrict _) hXp] at h2
    rw [hsm]
    exact h2
  have hZ : Measurable (fun ω (u : ℝ≥0) => X (τ ω + u) ω - X (τ ω) ω) := measurable_post hXL τ hτ
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_

  have hlim : Filter.Tendsto (fun n : ℕ => ∫ x, f x ∂((P.restrict A).map
      (fun ω => I.restrict (fun u => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω))))
      Filter.atTop (nhds (∫ x, f x ∂((P.restrict A).map
        (fun ω => I.restrict (fun u => X (τ ω + u) ω - X (τ ω) ω))))) := by
    have hmeas : ∀ n : ℕ, Measurable
        (fun ω => I.restrict (fun u => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω)) := fun n =>
      (Finset.measurable_restrict _).comp
        (measurable_pi_lambda _ fun u => measurable_post_dyad X hXL.measurable τ hτ n u)
    have hm1 : ∀ n : ℕ, ∫ x, f x ∂((P.restrict A).map
        (fun ω => I.restrict (fun u => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω))) =
        ∫ ω, f (I.restrict (fun u => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω)) ∂(P.restrict A) :=
      fun n => integral_map (hmeas n).aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [hm1]
    have hZI : Measurable (fun ω => I.restrict (fun u => X (τ ω + u) ω - X (τ ω) ω)) :=
      (Finset.measurable_restrict _).comp hZ
    rw [integral_map hZI.aemeasurable f.continuous.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm _)
      (Filter.Eventually.of_forall fun ω => ?_)
    · exact (f.continuous.measurable.comp (hmeas n)).aestronglyMeasurable
    · refine (f.continuous.tendsto _).comp ?_
      exact tendsto_pi_nhds.2 fun u => tendsto_post_dyad hXL τ ω u
  have hconst : ∀ n : ℕ, ∫ x, f x ∂((P.restrict A).map
      (fun ω => I.restrict (fun u => X (dyad n τ ω + u) ω - X (dyad n τ ω) ω))) =
      ∫ x, f x ∂((P A).toNNReal • P.map (fun ω => I.restrict (fun u => X u ω))) :=
    fun n => by rw [hn n]
  simp_rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem strongMarkov {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → ℝ≥0) (hτ : Measurable τ) (A : Set Ω)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t})) :
    (P.restrict A).map (fun ω (u : ℝ≥0) => X (τ ω + u) ω - X (τ ω) ω) =
      (P A).toNNReal • P.map (fun ω (u : ℝ≥0) => X u ω) := by
  have hXL := hX.isSNLevy
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) := measurable_pi_lambda _ fun u => hXL.measurable u
  have hZ : Measurable (fun ω (u : ℝ≥0) => X (τ ω + u) ω - X (τ ω) ω) := measurable_post hXL τ hτ
  have h1 : IsProjectiveLimit ((P.restrict A).map (fun ω (u : ℝ≥0) => X (τ ω + u) ω - X (τ ω) ω))
      (fun I => ((P A).toNNReal • P.map (fun ω (u : ℝ≥0) => X u ω)).map I.restrict) := by
    intro I
    show _ = Measure.map I.restrict ((P A).toNNReal • Measure.map (fun ω (u : ℝ≥0) => X u ω) P)
    rw [Measure.map_map (Finset.measurable_restrict _) hZ, Measure.map_smul,
      Measure.map_map (Finset.measurable_restrict _) hXp]
    exact map_restrict_fdd 𝓕 P X hX τ hτ A hA I
  exact h1.unique (fun I => rfl)

theorem strongMarkov_set {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → ℝ≥0) (hτ : Measurable τ) (A : Set Ω) (hAm : MeasurableSet A)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t})) (B : Set (ℝ≥0 → ℝ)) (hB : MeasurableSet B) :
    P (A ∩ {ω | (fun u => X (τ ω + u) ω - X (τ ω) ω) ∈ B}) =
      P A * P {ω | (fun u => X u ω) ∈ B} := by
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hX.isSNLevy.measurable u
  have hZ := measurable_post hX.isSNLevy τ hτ
  have h := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ B) (strongMarkov 𝓕 P X hX τ hτ A hA)
  rw [Measure.map_apply hZ hB, Measure.restrict_apply (hZ hB), Measure.smul_apply,
    Measure.map_apply hXp hB, ENNReal.smul_def, ENNReal.coe_toNNReal (measure_ne_top P A),
    smul_eq_mul] at h
  rw [Set.inter_comm]; exact h

end Avram2004.Markov92562e40

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Avram2004.Markov92562e40

theorem creep_path (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t)
    (hll : ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l))
    (hnj : ∀ t : ℝ≥0, 0 < t → f t ≤ Function.leftLim f t) (h0 : f 0 = 0)
    {a : ℝ} (ha : 0 ≤ a) (hne : ∃ t, a < f t) :
    f (sInf {t | a < f t}) = a := by
  set S := {t | a < f t} with hS
  have hbdd : BddBelow S := OrderBot.bddBelow S
  have hSne : S.Nonempty := hne
  set τ := sInf S with hτ
  have hbefore : ∀ t, t < τ → f t ≤ a := by
    intro t ht
    by_contra h
    exact (not_le.mpr ht) (csInf_le hbdd (not_le.mp h))
  have hge : a ≤ f τ := by
    by_contra h
    push_neg at h
    have hev : ∀ᶠ t in 𝓝[≥] τ, f t < a := (hrc τ).eventually (gt_mem_nhds h)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
    have hut : u ≤ τ := by
      apply le_csInf hSne
      intro x hx
      by_contra hxu
      push_neg at hxu
      have hx1 : τ ≤ x := csInf_le hbdd hx
      have hfx : f x < a := hsub ⟨hx1, hxu⟩
      exact absurd hx (not_lt.mpr hfx.le)
    exact absurd (show τ < u from hu) (not_lt.mpr hut)
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ τ) with h | h
  · rw [← h, h0] at hge ⊢
    linarith
  · obtain ⟨l, hl⟩ := hll τ h
    haveI : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
    have hlim : Function.leftLim f τ = l := leftLim_eq_of_tendsto hl
    have hla : l ≤ a := le_of_tendsto hl (eventually_nhdsWithin_of_forall fun t ht => hbefore t ht)
    have := hnj τ h
    linarith

noncomputable def hitT {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf ({t | a < X t ω} ∪ Set.Ici T)

lemma hitT_le {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) (ω : Ω) : hitT X a T ω ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_union_right _ (Set.mem_Ici.mpr le_rfl))

lemma hitT_lt_iff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ≥0) :
    hitT X a T ω < s ↔ T < s ∨ ∃ t, t < s ∧ a < X t ω := by
  unfold hitT
  rw [csInf_lt_iff (OrderBot.bddBelow _) ⟨T, Set.mem_union_right _ (Set.mem_Ici.mpr le_rfl)⟩]
  constructor
  · rintro ⟨t, ht | ht, hts⟩
    · exact Or.inr ⟨t, hts, ht⟩
    · exact Or.inl (lt_of_le_of_lt ht hts)
  · rintro (h | ⟨t, hts, ht⟩)
    · exact ⟨T, Set.mem_union_right _ (Set.mem_Ici.mpr le_rfl), h⟩
    · exact ⟨t, Or.inl ht, hts⟩

lemma exists_rat_hit (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) {a : ℝ}
    {s : ℝ≥0} (h : ∃ t, t < s ∧ a < f t) :
    ∃ q : ℚ, Real.toNNReal q < s ∧ a < f (Real.toNNReal q) := by
  obtain ⟨t, hts, ht⟩ := h
  have hev : ∀ᶠ r in 𝓝[≥] t, a < f r := (hrc t).eventually (lt_mem_nhds ht)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have hlt : (t : ℝ) < ((min u s : ℝ≥0) : ℝ) := by exact_mod_cast lt_min hu hts
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
  have hqe : ((Real.toNNReal q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
  have h1 : t ≤ Real.toNNReal q := by rw [← NNReal.coe_le_coe, hqe]; exact hq1.le
  have h2 : Real.toNNReal q < min u s := by rw [← NNReal.coe_lt_coe, hqe]; exact hq2
  exact ⟨q, lt_of_lt_of_le h2 (min_le_right _ _), hsub ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩⟩

lemma measurableSet_hitT_lt {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevyWrt 𝓕 P X) (a : ℝ) (T s : ℝ≥0) :
    MeasurableSet[𝓕 s] {ω | hitT X a T ω < s} := by
  have heq : {ω | hitT X a T ω < s} = {ω | T < s} ∪
      ⋃ q : ℚ, {ω | Real.toNNReal q < s ∧ a < X (Real.toNNReal q) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, hitT_lt_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (exists_rat_hit _ (hX.isSNLevy.right_continuous ω) h)
    · rintro (h | ⟨q, hq, hq'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, hq, hq'⟩
  rw [heq]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun q => ?_)
  · by_cases h : T < s
    · simp [h]
    · simp [h]
  · by_cases h : Real.toNNReal q < s
    · have hm : MeasurableSet[𝓕 (Real.toNNReal q)] (X (Real.toNNReal q) ⁻¹' Set.Ioi a) :=
        (hX.adapted (Real.toNNReal q)) measurableSet_Ioi
      convert 𝓕.mono h.le _ hm using 1
      ext ω
      simp [h]
    · simp [h]

lemma measurableSet_hitT_le {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevyWrt 𝓕 P X) (a : ℝ) (T t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | hitT X a T ω ≤ t} := by
  have := hX.right_continuous_filtration
  have hst : IsStoppingTime 𝓕 (fun ω => ((hitT X a T ω : ℝ≥0) : WithTop ℝ≥0)) := by
    apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
    intro i
    show MeasurableSet[𝓕 i] {ω | ((hitT X a T ω : ℝ≥0) : WithTop ℝ≥0) < (i : WithTop ℝ≥0)}
    simp only [WithTop.coe_lt_coe]
    exact measurableSet_hitT_lt 𝓕 hX a T i
  have h := hst t
  simp only [WithTop.coe_le_coe] at h
  exact h

lemma measurable_hitT {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : Shared.IsSNLevyWrt 𝓕 P X) (a : ℝ) (T : ℝ≥0) :
    Measurable (hitT X a T) :=
  measurable_of_Iic fun t => 𝓕.le t _ (measurableSet_hitT_le 𝓕 hX a T t)

lemma hitT_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) (ω : Ω)
    (h : ∃ t, t < T ∧ a < X t ω) : hitT X a T ω = sInf {t | a < X t ω} := by
  obtain ⟨t0, ht0T, ht0⟩ := h
  have hSne : ({t | a < X t ω} : Set ℝ≥0).Nonempty := ⟨t0, ht0⟩
  apply le_antisymm
  · exact le_csInf hSne fun x hx => csInf_le (OrderBot.bddBelow _) (Set.mem_union_left _ hx)
  · apply le_csInf ⟨T, Set.mem_union_right _ (Set.mem_Ici.mpr le_rfl)⟩
    rintro x (hx | hx)
    · exact csInf_le (OrderBot.bddBelow _) hx
    · exact le_trans (csInf_le (OrderBot.bddBelow _) ht0) (le_trans ht0T.le hx)

theorem creep_hitT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0) (ω : Ω)
    (h : ∃ t, t < T ∧ a < X t ω) : X (hitT X a T ω) ω = a := by
  rw [hitT_eq X a T ω h]
  obtain ⟨t0, -, ht0⟩ := h
  exact creep_path (fun r => X r ω) (hX.right_continuous ω) (hX.left_limits ω)
    (hX.no_positive_jumps ω) (hX.start_zero ω) ha ⟨t0, ht0⟩

lemma le_of_lt_hitT {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) (ω : Ω) (t : ℝ≥0)
    (ht : t < hitT X a T ω) : X t ω ≤ a := by
  by_contra h
  exact (not_le.mpr ht) (csInf_le (OrderBot.bddBelow _) (Set.mem_union_left _ (not_le.mp h)))

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

def exceedSet (c : ℝ) : Set (ℝ≥0 → ℝ) := ⋃ q : ℚ, {f | c < f (Real.toNNReal q)}

lemma measurableSet_exceedSet (c : ℝ) : MeasurableSet (exceedSet c) :=
  MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (measurable_pi_apply _)

lemma mem_exceedSet_iff (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) (c : ℝ) :
    f ∈ exceedSet c ↔ ∃ t, c < f t := by
  simp only [exceedSet, Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, hq⟩
  · rintro ⟨t, ht⟩
    obtain ⟨q, -, hq⟩ := exists_rat_hit f hrc (s := t + 1) ⟨t, lt_add_one t, ht⟩
    exact ⟨q, hq⟩

lemma post_rc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (d : ℝ≥0) (ω : Ω) :
    ∀ u, ContinuousWithinAt (fun u => X (d + u) ω - X d ω) (Set.Ici u) u := by
  intro u
  have h1 : ContinuousWithinAt (fun r => X r ω) (Set.Ici (d + u)) (d + u) :=
    hX.right_continuous ω (d + u)
  have h2 : ContinuousWithinAt (fun v : ℝ≥0 => d + v) (Set.Ici u) u :=
    (continuous_const.add continuous_id).continuousWithinAt
  have h3 := h1.comp h2 (fun x hx => (add_le_add le_rfl hx : d + u ≤ d + x))
  exact h3.sub continuousWithinAt_const

lemma mem_A_iff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (T : ℝ≥0) (ω : Ω) :
    hitT X a T ω < T ↔ ∃ t, t < T ∧ a < X t ω := by
  rw [hitT_lt_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h
  · exact Or.inr

theorem sup_mult {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P {ω | ∃ t, a + b < X t ω} = P {ω | ∃ t, a < X t ω} * P {ω | ∃ t, b < X t ω} := by
  have hXL := hX.isSNLevy
  have hE : ∀ c, {ω | ∃ t, c < X t ω} = {ω | (fun u => X u ω) ∈ exceedSet c} := by
    intro c
    ext ω
    exact (mem_exceedSet_iff _ (hXL.right_continuous ω) c).symm
  set A : ℕ → Set Ω := fun n => {ω | hitT X a (n : ℝ≥0) ω < (n : ℝ≥0)} with hAdef
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    𝓕.le _ _ (measurableSet_hitT_lt 𝓕 hX a (n : ℝ≥0) (n : ℝ≥0))
  have hAst : ∀ n (t : ℝ≥0), MeasurableSet[𝓕 t] (A n ∩ {ω | hitT X a (n : ℝ≥0) ω ≤ t}) := by
    intro n t
    by_cases ht : (n : ℝ≥0) ≤ t
    · exact (𝓕.mono ht _ (measurableSet_hitT_lt 𝓕 hX a (n : ℝ≥0) (n : ℝ≥0))).inter
        (measurableSet_hitT_le 𝓕 hX a _ t)
    · push_neg at ht
      have heq : A n ∩ {ω | hitT X a (n : ℝ≥0) ω ≤ t} = {ω | hitT X a (n : ℝ≥0) ω ≤ t} := by
        ext ω
        exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt h ht, h⟩⟩
      rw [heq]
      exact measurableSet_hitT_le 𝓕 hX a _ t
  have hkey : ∀ n, A n ∩ {ω | ∃ t, a + b < X t ω} =
      A n ∩ {ω | (fun u => X (hitT X a (n : ℝ≥0) ω + u) ω - X (hitT X a (n : ℝ≥0) ω) ω) ∈
        exceedSet b} := by
    intro n
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hA, t, ht⟩
      refine ⟨hA, ?_⟩
      have hcr := creep_hitT hXL ha (n : ℝ≥0) ω ((mem_A_iff X a _ ω).mp hA)
      rw [mem_exceedSet_iff _ (post_rc hXL _ ω)]
      have hτt : hitT X a (n : ℝ≥0) ω ≤ t := by
        by_contra h
        have := le_of_lt_hitT X a (n : ℝ≥0) ω t (not_le.mp h)
        linarith
      refine ⟨t - hitT X a (n : ℝ≥0) ω, ?_⟩
      rw [add_tsub_cancel_of_le hτt, hcr]
      linarith
    · rintro ⟨hA, hpost⟩
      refine ⟨hA, ?_⟩
      have hcr := creep_hitT hXL ha (n : ℝ≥0) ω ((mem_A_iff X a _ ω).mp hA)
      rw [mem_exceedSet_iff _ (post_rc hXL _ ω)] at hpost
      obtain ⟨u, hu⟩ := hpost
      rw [hcr] at hu
      exact ⟨_, by linarith⟩
  have hSM : ∀ n, P (A n ∩ {ω | ∃ t, a + b < X t ω}) = P (A n) * P {ω | ∃ t, b < X t ω} := by
    intro n
    rw [hkey n, hE b]
    exact strongMarkov_set 𝓕 P X hX _ (measurable_hitT 𝓕 hX a _) (A n) (hAm n) (hAst n)
      (exceedSet b) (measurableSet_exceedSet b)
  have hAmono : Monotone A := by
    intro i j hij ω hω
    simp only [hAdef, Set.mem_setOf_eq, mem_A_iff] at hω ⊢
    obtain ⟨t, ht, ht'⟩ := hω
    exact ⟨t, lt_of_lt_of_le ht (by exact_mod_cast hij), ht'⟩
  have hAU : ⋃ n, A n = {ω | ∃ t, a < X t ω} := by
    ext ω
    simp only [hAdef, Set.mem_iUnion, Set.mem_setOf_eq, mem_A_iff]
    constructor
    · rintro ⟨n, t, -, ht⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact ⟨n, t, hn, ht⟩
  have hsub : {ω | ∃ t, a + b < X t ω} ⊆ {ω | ∃ t, a < X t ω} := by
    rintro ω ⟨t, ht⟩
    exact ⟨t, by linarith⟩
  have hlim1 : Filter.Tendsto (fun n => P (A n ∩ {ω | ∃ t, a + b < X t ω})) Filter.atTop
      (𝓝 (P {ω | ∃ t, a + b < X t ω})) := by
    have hmono : Monotone fun n => A n ∩ {ω | ∃ t, a + b < X t ω} :=
      fun i j hij => Set.inter_subset_inter_left _ (hAmono hij)
    have h := tendsto_measure_iUnion_atTop (μ := P) hmono
    rwa [← Set.iUnion_inter, hAU, Set.inter_eq_right.mpr hsub] at h
  have hlim2 : Filter.Tendsto (fun n => P (A n) * P {ω | ∃ t, b < X t ω}) Filter.atTop
      (𝓝 (P {ω | ∃ t, a < X t ω} * P {ω | ∃ t, b < X t ω})) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) hAmono
    rw [hAU] at h
    exact ENNReal.Tendsto.mul_const h (Or.inr (measure_ne_top _ _))
  simp_rw [hSM] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

def tauSigma {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (τ : Ω → ℝ≥0) (A : Set Ω)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t})) : MeasurableSpace ℝ≥0 :=
  { MeasurableSet' := fun s => ∀ t, MeasurableSet[𝓕 t] ((A ∩ τ ⁻¹' s) ∩ {ω | τ ω ≤ t})
    measurableSet_empty := fun t => by simp
    measurableSet_compl := fun s hs t => by
      have : (A ∩ τ ⁻¹' sᶜ) ∩ {ω | τ ω ≤ t} =
          (A ∩ {ω | τ ω ≤ t}) \ ((A ∩ τ ⁻¹' s) ∩ {ω | τ ω ≤ t}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_diff,
          Set.mem_setOf_eq]
        tauto
      rw [this]
      exact (hA t).diff (hs t)
    measurableSet_iUnion := fun f hf t => by
      have : (A ∩ τ ⁻¹' ⋃ i, f i) ∩ {ω | τ ω ≤ t} = ⋃ i, (A ∩ τ ⁻¹' f i) ∩ {ω | τ ω ≤ t} := by
        ext ω
        simp only [Set.preimage_iUnion, Set.mem_inter_iff, Set.mem_iUnion]
        tauto
      rw [this]
      exact MeasurableSet.iUnion fun i => hf i t }

lemma stopped_preimage {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → ℝ≥0) (A : Set Ω) (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t}))
    (s : Set ℝ≥0) (hs : MeasurableSet s) :
    ∀ t, MeasurableSet[𝓕 t] ((A ∩ τ ⁻¹' s) ∩ {ω | τ ω ≤ t}) := by
  have hle : NNReal.measurableSpace ≤ tauSigma 𝓕 τ A hA := by
    rw [@BorelSpace.measurable_eq ℝ≥0 _ NNReal.measurableSpace _, borel_eq_generateFrom_Iic]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨r, rfl⟩ t
    have : (A ∩ τ ⁻¹' Set.Iic r) ∩ {ω | τ ω ≤ t} = A ∩ {ω | τ ω ≤ min r t} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq, le_min_iff]
      tauto
    rw [this]
    exact 𝓕.mono (min_le_right r t) _ (hA (min r t))
  exact hle s hs

theorem strongMarkov_joint {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    (τ : Ω → ℝ≥0) (hτ : Measurable τ) (A : Set Ω) (hAm : MeasurableSet A)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t})) :
    (P.restrict A).map (fun ω => (τ ω, fun u => X (τ ω + u) ω - X (τ ω) ω)) =
      ((P.restrict A).map τ).prod (P.map (fun ω (u : ℝ≥0) => X u ω)) := by
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hX.isSNLevy.measurable u
  have hZ := measurable_post hX.isSNLevy τ hτ
  symm
  apply Measure.prod_eq
  intro s B hs hB
  rw [Measure.map_apply (hτ.prodMk hZ) (hs.prod hB), Measure.map_apply hτ hs,
    Measure.map_apply hXp hB, Measure.restrict_apply ((hτ.prodMk hZ) (hs.prod hB)),
    Measure.restrict_apply (hτ hs)]
  have h := strongMarkov_set 𝓕 P X hX τ hτ (A ∩ τ ⁻¹' s) (hAm.inter (hτ hs))
    (stopped_preimage 𝓕 τ A hA s hs) B hB
  rw [Set.inter_comm (τ ⁻¹' s) A]
  refine Eq.trans ?_ h
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_setOf_eq]
  tauto

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

noncomputable def pass {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (c : ℝ) (ω : Ω) : ℝ≥0 :=
  sInf {t | c < X t ω}

noncomputable def passQ (c : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0 :=
  sInf {r | ∃ q : ℚ, Real.toNNReal q = r ∧ c < f r}

lemma passQ_lt_iff (c : ℝ) (f : ℝ≥0 → ℝ) (s : ℝ≥0) (hf : f ∈ exceedSet c) :
    passQ c f < s ↔ ∃ q : ℚ, Real.toNNReal q < s ∧ c < f (Real.toNNReal q) := by
  have hne : ({r | ∃ q : ℚ, Real.toNNReal q = r ∧ c < f r} : Set ℝ≥0).Nonempty := by
    simp only [exceedSet, Set.mem_iUnion, Set.mem_setOf_eq] at hf
    obtain ⟨q, hq⟩ := hf
    exact ⟨_, q, rfl, hq⟩
  unfold passQ
  rw [csInf_lt_iff (OrderBot.bddBelow _) hne]
  constructor
  · rintro ⟨r, ⟨q, rfl, hq⟩, hr⟩
    exact ⟨q, hr, hq⟩
  · rintro ⟨q, hqs, hq⟩
    exact ⟨_, ⟨q, rfl, hq⟩, hqs⟩

lemma passQ_of_not (c : ℝ) (f : ℝ≥0 → ℝ) (hf : f ∉ exceedSet c) : passQ c f = 0 := by
  have : ({r | ∃ q : ℚ, Real.toNNReal q = r ∧ c < f r} : Set ℝ≥0) = ∅ := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨q, rfl, hq⟩
    exact hf (Set.mem_iUnion.mpr ⟨q, hq⟩)
  unfold passQ
  rw [this, NNReal.sInf_empty]

lemma measurable_passQ (c : ℝ) : Measurable (passQ c) := by
  refine measurable_of_Iio fun s => ?_
  have heq : passQ c ⁻¹' Set.Iio s = ((exceedSet c)ᶜ ∩ {_f | (0 : ℝ≥0) < s}) ∪
      ⋃ q : ℚ, {f | Real.toNNReal q < s ∧ c < f (Real.toNNReal q)} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion]
    by_cases hf : f ∈ exceedSet c
    · rw [passQ_lt_iff c f s hf]
      simp [hf]
    · rw [passQ_of_not c f hf]
      constructor
      · intro h
        exact Or.inl ⟨hf, h⟩
      · rintro (⟨-, h⟩ | ⟨q, -, hq⟩)
        · exact h
        · exact absurd (Set.mem_iUnion.mpr ⟨q, hq⟩) hf
  rw [heq]
  refine ((measurableSet_exceedSet c).compl.inter ?_).union (MeasurableSet.iUnion fun q => ?_)
  · by_cases h : (0 : ℝ≥0) < s <;> simp [h]
  · by_cases h : Real.toNNReal q < s
    · have hm : MeasurableSet {f : ℝ≥0 → ℝ | c < f (Real.toNNReal q)} :=
        measurableSet_lt measurable_const (measurable_pi_apply _)
      convert hm using 1
      ext f
      simp [h]
    · simp [h]

lemma passQ_eq (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) (c : ℝ)
    (hne : ∃ t, c < f t) : passQ c f = sInf {t | c < f t} := by
  have hf : f ∈ exceedSet c := (mem_exceedSet_iff f hrc c).mpr hne
  apply le_antisymm
  · apply le_csInf hne
    intro t ht
    by_contra h
    push_neg at h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_hit f hrc (s := passQ c f) ⟨t, h, ht⟩
    exact absurd ((passQ_lt_iff c f _ hf).mpr ⟨q, hq1, hq2⟩) (lt_irrefl _)
  · by_contra h
    push_neg at h
    obtain ⟨q, hq1, hq2⟩ := (passQ_lt_iff c f _ hf).mp h
    exact absurd (csInf_le (OrderBot.bddBelow {t | c < f t})
      (show Real.toNNReal q ∈ {t | c < f t} from hq2)) (not_le.mpr hq1)

lemma pass_eq_passQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (c : ℝ) (ω : Ω) : pass X c ω = passQ c (fun u => X u ω) := by
  by_cases h : ∃ t, c < X t ω
  · exact (passQ_eq _ (hX.right_continuous ω) c h).symm
  · have h1 : ({t | c < X t ω} : Set ℝ≥0) = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ht => h ⟨t, ht⟩
    unfold pass
    rw [h1, NNReal.sInf_empty, passQ_of_not]
    rwa [mem_exceedSet_iff _ (hX.right_continuous ω)]

lemma measurable_pass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (c : ℝ) : Measurable (pass X c) := by
  have : pass X c = fun ω => passQ c (fun u => X u ω) := funext (pass_eq_passQ hX c)
  rw [this]
  exact (measurable_passQ c).comp (measurable_pi_lambda _ fun u => hX.measurable u)

lemma pass_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Ω)
    (h : ∃ t, a + b < X t ω) :
    pass X (a + b) ω =
      pass X a ω + passQ b (fun u => X (pass X a ω + u) ω - X (pass X a ω) ω) := by
  have hA : ∃ t, a < X t ω := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by linarith⟩
  set d := pass X a ω with hd
  have hcr : X d ω = a := creep_path (fun r => X r ω) (hX.right_continuous ω)
    (hX.left_limits ω) (hX.no_positive_jumps ω) (hX.start_zero ω) ha hA
  have hbefore : ∀ t, t < d → X t ω ≤ a := fun t ht => by
    by_contra h'
    exact (not_le.mpr ht) (csInf_le (OrderBot.bddBelow _) (not_le.mp h'))
  have hU : ∃ u, b < X (d + u) ω - X d ω := by
    obtain ⟨t, ht⟩ := h
    have hdt : d ≤ t := by
      by_contra h'
      have := hbefore t (not_le.mp h')
      linarith
    exact ⟨t - d, by rw [add_tsub_cancel_of_le hdt, hcr]; linarith⟩
  rw [passQ_eq _ (post_rc hX d ω) b hU]
  have himg : {t | a + b < X t ω} = (fun u => d + u) '' {u | b < X (d + u) ω - X d ω} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro ht
      have hdt : d ≤ t := by
        by_contra h'
        have := hbefore t (not_le.mp h')
        linarith
      exact ⟨t - d, by rw [add_tsub_cancel_of_le hdt, hcr]; linarith, add_tsub_cancel_of_le hdt⟩
    · rintro ⟨u, hu, rfl⟩
      rw [hcr] at hu
      linarith
  show sInf {t | a + b < X t ω} = _
  rw [himg]
  exact (Monotone.map_csInf_of_continuousAt (f := fun u : ℝ≥0 => d + u)
    (continuous_const.add continuous_id).continuousAt (fun x y hxy => add_le_add le_rfl hxy)
    hU (OrderBot.bddBelow _)).symm

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

noncomputable def expPass {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q c : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(q * (pass X c ω : ℝ))))

noncomputable def gQ (q b : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  (exceedSet b).indicator (fun f => ENNReal.ofReal (Real.exp (-(q * (passQ b f : ℝ))))) f

lemma measurable_kq (q : ℝ) : Measurable (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-(q * (s : ℝ))))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.mul measurable_coe_nnreal_real).neg))

lemma measurable_gQ (q b : ℝ) : Measurable (gQ q b) :=
  ((measurable_kq q).comp (measurable_passQ b)).indicator (measurableSet_exceedSet b)

lemma measurable_expPass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (q c : ℝ) : Measurable (expPass X q c) :=
  (measurable_kq q).comp (measurable_pass hX c)

lemma post_exceed_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Ω)
    (hA : ∃ t, a < X t ω) :
    (∃ t, a + b < X t ω) ↔ ∃ u, b < X (pass X a ω + u) ω - X (pass X a ω) ω := by
  set d := pass X a ω with hd
  have hcr : X d ω = a := creep_path (fun r => X r ω) (hX.right_continuous ω)
    (hX.left_limits ω) (hX.no_positive_jumps ω) (hX.start_zero ω) ha hA
  have hbefore : ∀ t, t < d → X t ω ≤ a := fun t ht => by
    by_contra h'
    exact (not_le.mpr ht) (csInf_le (OrderBot.bddBelow _) (not_le.mp h'))
  constructor
  · rintro ⟨t, ht⟩
    have hdt : d ≤ t := by
      by_contra h'
      have := hbefore t (not_le.mp h')
      linarith
    exact ⟨t - d, by rw [add_tsub_cancel_of_le hdt, hcr]; linarith⟩
  · rintro ⟨u, hu⟩
    rw [hcr] at hu
    exact ⟨_, by linarith⟩

lemma key_point {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℝ) (T : ℝ≥0) (ω : Ω)
    (hT : hitT X a T ω < T) :
    {ω | ∃ t, a + b < X t ω}.indicator (expPass X q (a + b)) ω =
      ENNReal.ofReal (Real.exp (-(q * (hitT X a T ω : ℝ)))) *
        gQ q b (fun u => X (hitT X a T ω + u) ω - X (hitT X a T ω) ω) := by
  have hex := (mem_A_iff X a T ω).mp hT
  have hpa : hitT X a T ω = pass X a ω := hitT_eq X a T ω hex
  have hA : ∃ t, a < X t ω := by
    obtain ⟨t, -, ht⟩ := hex
    exact ⟨t, ht⟩
  rw [hpa]
  have hiff := post_exceed_iff hX ha hb ω hA
  by_cases h : ∃ t, a + b < X t ω
  · have h' : (fun u => X (pass X a ω + u) ω - X (pass X a ω) ω) ∈ exceedSet b :=
      (mem_exceedSet_iff _ (post_rc hX _ ω) b).mpr (hiff.mp h)
    rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ t, a + b < X t ω} from h), gQ,
      Set.indicator_of_mem h', expPass, pass_add hX ha hb ω h, NNReal.coe_add, mul_add, neg_add,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  · have h' : (fun u => X (pass X a ω + u) ω - X (pass X a ω) ω) ∉ exceedSet b := fun h' =>
      h (hiff.mpr ((mem_exceedSet_iff _ (post_rc hX _ ω) b).mp h'))
    rw [Set.indicator_of_notMem (show ω ∉ {ω | ∃ t, a + b < X t ω} from h), gQ,
      Set.indicator_of_notMem h', mul_zero]

theorem laplace_mult {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ω in {ω | ∃ t, a + b < X t ω}, expPass X q (a + b) ω ∂P =
      (∫⁻ ω in {ω | ∃ t, a < X t ω}, expPass X q a ω ∂P) *
        ∫⁻ ω in {ω | ∃ t, b < X t ω}, expPass X q b ω ∂P := by
  have hXL := hX.isSNLevy
  have hXp : Measurable (fun ω (u : ℝ≥0) => X u ω) :=
    measurable_pi_lambda _ fun u => hXL.measurable u
  have hE : ∀ c, {ω | ∃ t, c < X t ω} = {ω | (fun u => X u ω) ∈ exceedSet c} := by
    intro c
    ext ω
    exact (mem_exceedSet_iff _ (hXL.right_continuous ω) c).symm
  have hEm : ∀ c, MeasurableSet {ω | ∃ t, c < X t ω} := fun c => by
    rw [hE c]
    exact hXp (measurableSet_exceedSet c)
  set A : ℕ → Set Ω := fun n => {ω | hitT X a (n : ℝ≥0) ω < (n : ℝ≥0)} with hAdef
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    𝓕.le _ _ (measurableSet_hitT_lt 𝓕 hX a (n : ℝ≥0) (n : ℝ≥0))
  have hAst : ∀ n (t : ℝ≥0), MeasurableSet[𝓕 t] (A n ∩ {ω | hitT X a (n : ℝ≥0) ω ≤ t}) := by
    intro n t
    by_cases ht : (n : ℝ≥0) ≤ t
    · exact (𝓕.mono ht _ (measurableSet_hitT_lt 𝓕 hX a (n : ℝ≥0) (n : ℝ≥0))).inter
        (measurableSet_hitT_le 𝓕 hX a _ t)
    · push_neg at ht
      have heq : A n ∩ {ω | hitT X a (n : ℝ≥0) ω ≤ t} = {ω | hitT X a (n : ℝ≥0) ω ≤ t} := by
        ext ω
        exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt h ht, h⟩⟩
      rw [heq]
      exact measurableSet_hitT_le 𝓕 hX a _ t
  have hgX : ∫⁻ ω, gQ q b (fun u => X u ω) ∂P = ∫⁻ ω in {ω | ∃ t, b < X t ω}, expPass X q b ω ∂P := by
    rw [← lintegral_indicator (hEm b)]
    congr 1
    funext ω
    by_cases h : ∃ t, b < X t ω
    · have h' : (fun u => X u ω) ∈ exceedSet b :=
        (mem_exceedSet_iff _ (hXL.right_continuous ω) b).mpr h
      rw [gQ, Set.indicator_of_mem h', Set.indicator_of_mem (show ω ∈ {ω | ∃ t, b < X t ω} from h),
        expPass, pass_eq_passQ hXL]
    · have h' : (fun u => X u ω) ∉ exceedSet b := fun h' =>
        h ((mem_exceedSet_iff _ (hXL.right_continuous ω) b).mp h')
      rw [gQ, Set.indicator_of_notMem h',
        Set.indicator_of_notMem (show ω ∉ {ω | ∃ t, b < X t ω} from h)]
  have hstep : ∀ n, ∫⁻ ω in A n ∩ {ω | ∃ t, a + b < X t ω}, expPass X q (a + b) ω ∂P =
      (∫⁻ ω in A n, expPass X q a ω ∂P) * ∫⁻ ω in {ω | ∃ t, b < X t ω}, expPass X q b ω ∂P := by
    intro n
    have hτ := measurable_hitT 𝓕 hX a (n : ℝ≥0)
    have hZ := measurable_post hXL _ hτ
    have hF : Measurable (fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
        ENNReal.ofReal (Real.exp (-(q * (z.1 : ℝ)))) * gQ q b z.2) :=
      ((measurable_kq q).comp measurable_fst).mul ((measurable_gQ q b).comp measurable_snd)
    calc ∫⁻ ω in A n ∩ {ω | ∃ t, a + b < X t ω}, expPass X q (a + b) ω ∂P
        = ∫⁻ ω in A n, {ω | ∃ t, a + b < X t ω}.indicator (expPass X q (a + b)) ω ∂P := by
          rw [Set.inter_comm, ← Measure.restrict_restrict (hEm _), lintegral_indicator (hEm _)]
      _ = ∫⁻ ω in A n, ENNReal.ofReal (Real.exp (-(q * (hitT X a (n : ℝ≥0) ω : ℝ)))) *
            gQ q b (fun u => X (hitT X a (n : ℝ≥0) ω + u) ω - X (hitT X a (n : ℝ≥0) ω) ω) ∂P :=
          setLIntegral_congr_fun (hAm n) (fun ω hω => key_point hXL ha hb q _ ω hω)
      _ = ∫⁻ z, ENNReal.ofReal (Real.exp (-(q * (z.1 : ℝ)))) * gQ q b z.2
            ∂((P.restrict (A n)).map (fun ω => (hitT X a (n : ℝ≥0) ω,
              fun u => X (hitT X a (n : ℝ≥0) ω + u) ω - X (hitT X a (n : ℝ≥0) ω) ω))) := by
          rw [lintegral_map hF (hτ.prodMk hZ)]
      _ = ∫⁻ z, ENNReal.ofReal (Real.exp (-(q * (z.1 : ℝ)))) * gQ q b z.2
            ∂(((P.restrict (A n)).map (hitT X a (n : ℝ≥0))).prod
              (P.map (fun ω (u : ℝ≥0) => X u ω))) := by
          rw [strongMarkov_joint 𝓕 P X hX _ hτ (A n) (hAm n) (hAst n)]
      _ = (∫⁻ s, ENNReal.ofReal (Real.exp (-(q * (s : ℝ)))) ∂((P.restrict (A n)).map
              (hitT X a (n : ℝ≥0)))) * ∫⁻ f, gQ q b f ∂(P.map (fun ω (u : ℝ≥0) => X u ω)) :=
          lintegral_prod_mul (measurable_kq q).aemeasurable (measurable_gQ q b).aemeasurable
      _ = (∫⁻ ω in A n, ENNReal.ofReal (Real.exp (-(q * (hitT X a (n : ℝ≥0) ω : ℝ)))) ∂P) *
            ∫⁻ ω, gQ q b (fun u => X u ω) ∂P := by
          rw [lintegral_map (measurable_kq q) hτ, lintegral_map (measurable_gQ q b) hXp]
      _ = (∫⁻ ω in A n, expPass X q a ω ∂P) *
            ∫⁻ ω in {ω | ∃ t, b < X t ω}, expPass X q b ω ∂P := by
          rw [hgX]
          congr 1
          refine setLIntegral_congr_fun (hAm n) (fun ω hω => ?_)
          rw [expPass, hitT_eq X a _ ω ((mem_A_iff X a _ ω).mp hω)]
          rfl
  have hAmono : Monotone A := by
    intro i j hij ω hω
    simp only [hAdef, Set.mem_setOf_eq, mem_A_iff] at hω ⊢
    obtain ⟨t, ht, ht'⟩ := hω
    exact ⟨t, lt_of_lt_of_le ht (by exact_mod_cast hij), ht'⟩
  have hAU : ⋃ n, A n = {ω | ∃ t, a < X t ω} := by
    ext ω
    simp only [hAdef, Set.mem_iUnion, Set.mem_setOf_eq, mem_A_iff]
    constructor
    · rintro ⟨n, t, -, ht⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact ⟨n, t, hn, ht⟩
  have hsub : {ω | ∃ t, a + b < X t ω} ⊆ {ω | ∃ t, a < X t ω} := by
    rintro ω ⟨t, ht⟩
    exact ⟨t, by linarith⟩
  have hfin : ∫⁻ ω in {ω | ∃ t, b < X t ω}, expPass X q b ω ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top P {ω | ∃ t, b < X t ω}) ?_
    calc ∫⁻ ω in {ω | ∃ t, b < X t ω}, expPass X q b ω ∂P
        ≤ ∫⁻ ω in {ω | ∃ t, b < X t ω}, 1 ∂P := by
          refine lintegral_mono fun ω => ?_
          exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg hq (NNReal.coe_nonneg _))))
      _ = P {ω | ∃ t, b < X t ω} := by rw [setLIntegral_const, one_mul]
  have hlim1 : Filter.Tendsto
      (fun n => ∫⁻ ω in A n ∩ {ω | ∃ t, a + b < X t ω}, expPass X q (a + b) ω ∂P) Filter.atTop
      (𝓝 (∫⁻ ω in {ω | ∃ t, a + b < X t ω}, expPass X q (a + b) ω ∂P)) := by
    have hmono : Monotone fun n => A n ∩ {ω | ∃ t, a + b < X t ω} :=
      fun i j hij => Set.inter_subset_inter_left _ (hAmono hij)
    have h := tendsto_measure_iUnion_atTop (μ := P.withDensity (expPass X q (a + b))) hmono
    rw [← Set.iUnion_inter, hAU, Set.inter_eq_right.mpr hsub, withDensity_apply _ (hEm _)] at h
    exact h.congr fun n => withDensity_apply _ ((hAm n).inter (hEm _))
  have hlim2 : Filter.Tendsto (fun n => (∫⁻ ω in A n, expPass X q a ω ∂P) *
      ∫⁻ ω in {ω | ∃ t, b < X t ω}, expPass X q b ω ∂P) Filter.atTop
      (𝓝 ((∫⁻ ω in {ω | ∃ t, a < X t ω}, expPass X q a ω ∂P) *
        ∫⁻ ω in {ω | ∃ t, b < X t ω}, expPass X q b ω ∂P)) := by
    have h := tendsto_measure_iUnion_atTop (μ := P.withDensity (expPass X q a)) hAmono
    rw [hAU, withDensity_apply _ (hEm _)] at h
    exact ENNReal.Tendsto.mul_const (h.congr fun n => withDensity_apply _ (hAm n)) (Or.inr hfin)
  simp_rw [hstep] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

end Avram2004.Markov92562e40

namespace Avram2004.Markov92562e40

lemma cauchy_real (g : ℝ → ℝ) (hmul : ∀ a b, 0 ≤ a → 0 ≤ b → g (a + b) = g a * g b)
    (hle : ∀ a, 0 ≤ a → g a ≤ 1) (hpos : ∀ a, 0 ≤ a → 0 < g a) :
    ∀ a, 0 ≤ a → g a = g 1 ^ a := by
  have h0 : g 0 = 1 := by
    have h := hmul 0 0 le_rfl le_rfl
    rw [add_zero] at h
    exact mul_left_cancel₀ (hpos 0 le_rfl).ne' (h.symm.trans (mul_one _).symm)
  have hanti : ∀ a b, 0 ≤ a → a ≤ b → g b ≤ g a := by
    intro a b ha hab
    have h := hmul a (b - a) ha (by linarith)
    rw [show a + (b - a) = b by ring] at h
    rw [h]
    exact mul_le_of_le_one_right (hpos a ha).le (hle _ (by linarith))
  have hpow : ∀ a, 0 ≤ a → ∀ n : ℕ, g (n * a) = g a ^ n := by
    intro a ha n
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hmul _ _ (by positivity) ha, ih, pow_succ]
  have hx : 0 < g 1 := hpos 1 zero_le_one
  have hrat : ∀ m n : ℕ, 0 < n → g (m / n) = g 1 ^ ((m : ℝ) / n) := by
    intro m n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : g (m / n) ^ n = g 1 ^ m := by
      rw [← hpow _ (by positivity) n, mul_div_cancel₀ _ hnR.ne']
      have h := hpow 1 zero_le_one m
      rwa [mul_one] at h
    have hgpos := hpos (m / n) (by positivity)
    calc g (m / n) = (g (m / n) ^ n) ^ ((n : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast hgpos.le hn.ne').symm
      _ = (g 1 ^ m) ^ ((n : ℝ)⁻¹) := by rw [h1]
      _ = g 1 ^ ((m : ℝ) / n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, div_eq_mul_inv]
  have hcont : Continuous (fun p : ℝ => g 1 ^ p) := Real.continuous_const_rpow hx.ne'
  have hgrid : ∀ u v : ℝ, 0 ≤ u → u < v →
      ∃ m n : ℕ, 0 < n ∧ u < (m : ℝ) / n ∧ (m : ℝ) / n < v := by
    intro u v hu huv
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr huv)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : 1 < (v - u) * ((n : ℝ) + 1) := by
      rw [div_lt_iff₀ hn1] at hn
      linarith
    have hfl := Nat.lt_floor_add_one (u * ((n : ℝ) + 1))
    have hfl2 := Nat.floor_le (by positivity : 0 ≤ u * ((n : ℝ) + 1))
    refine ⟨⌊u * ((n : ℝ) + 1)⌋₊ + 1, n + 1, n.succ_pos, ?_, ?_⟩
    · rw [lt_div_iff₀ (by exact_mod_cast n.succ_pos)]
      push_cast
      linarith
    · rw [div_lt_iff₀ (by exact_mod_cast n.succ_pos)]
      push_cast
      nlinarith
  intro a ha
  rcases ha.eq_or_lt with rfl | ha'
  · rw [h0, Real.rpow_zero]
  apply le_antisymm
  · by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (g a - g 1 ^ a) (by linarith)
    obtain ⟨m, n, hn, h1, h2⟩ :=
      hgrid (max 0 (a - δ)) a (le_max_left _ _) (max_lt ha' (by linarith))
    have hp0 : 0 ≤ (m : ℝ) / n := by positivity
    have hd : dist ((m : ℝ) / n) a < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (a - δ)]
    have hb := hball hd
    rw [Real.dist_eq, abs_lt] at hb
    have hge := hanti _ _ hp0 h2.le
    rw [hrat m n hn] at hge
    linarith [hb.2]
  · by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (g 1 ^ a - g a) (by linarith)
    obtain ⟨m, n, hn, h1, h2⟩ := hgrid a (a + δ) ha (by linarith)
    have hd : dist ((m : ℝ) / n) a < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hb := hball hd
    rw [Real.dist_eq, abs_lt] at hb
    have hle' := hanti a _ ha h1.le
    rw [hrat m n hn] at hle'
    linarith [hb.1]

lemma cauchy_ennreal (f : ℝ → ℝ≥0∞) (hmul : ∀ a b, 0 ≤ a → 0 ≤ b → f (a + b) = f a * f b)
    (hle : ∀ a, 0 ≤ a → f a ≤ 1) : ∀ a, 0 < a → f a = f 1 ^ a := by
  have hanti : ∀ a b, 0 ≤ a → a ≤ b → f b ≤ f a := by
    intro a b ha hab
    have h := hmul a (b - a) ha (by linarith)
    rw [show a + (b - a) = b by ring] at h
    rw [h]
    calc f a * f (b - a) ≤ f a * 1 := by gcongr; exact hle _ (by linarith)
      _ = f a := mul_one _
  have hpow : ∀ a, 0 ≤ a → ∀ n : ℕ, f (((n + 1 : ℕ) : ℝ) * a) = f a ^ (n + 1) := by
    intro a ha n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show (((k + 1 + 1 : ℕ) : ℝ)) * a = ((k + 1 : ℕ) : ℝ) * a + a by push_cast; ring,
        hmul _ _ (by positivity) ha, ih]
      ring
  have hfin : ∀ a, 0 ≤ a → f a ≠ ⊤ := fun a ha =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle a ha)
  by_cases h1 : f 1 = 0
  · intro a ha
    rw [h1, ENNReal.zero_rpow_of_pos ha]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
    have hz : f (1 / ((n : ℝ) + 1)) = 0 := by
      have h := hpow (1 / ((n : ℝ) + 1)) (by positivity) n
      rw [show (((n + 1 : ℕ) : ℝ)) * (1 / ((n : ℝ) + 1)) = 1 by push_cast; field_simp, h1] at h
      exact (pow_eq_zero_iff n.succ_ne_zero).mp h.symm
    exact le_antisymm (hz ▸ hanti _ _ (by positivity) hn.le) (by simp)
  · have hpos : ∀ a, 0 ≤ a → 0 < f a := by
      intro a ha
      obtain ⟨n, hn⟩ := exists_nat_ge a
      have h := hpow (a / ((n : ℝ) + 1)) (by positivity) n
      rw [show (((n + 1 : ℕ) : ℝ)) * (a / ((n : ℝ) + 1)) = a by push_cast; field_simp] at h
      rw [h]
      have hle1 : a / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      exact pos_iff_ne_zero.mpr (pow_ne_zero _
        (lt_of_lt_of_le (pos_iff_ne_zero.mpr h1) (hanti _ _ (by positivity) hle1)).ne')
    have hg : ∀ a, 0 ≤ a → (f a).toReal = (f 1).toReal ^ a :=
      cauchy_real (fun a => (f a).toReal)
        (fun a b ha hb => by rw [hmul a b ha hb, ENNReal.toReal_mul])
        (fun a ha => ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact hle a ha))
        (fun a ha => ENNReal.toReal_pos (hpos a ha).ne' (hfin a ha))
    intro a ha
    calc f a = ENNReal.ofReal (f a).toReal := (ENNReal.ofReal_toReal (hfin a ha.le)).symm
      _ = ENNReal.ofReal ((f 1).toReal ^ a) := by rw [hg a ha.le]
      _ = ENNReal.ofReal (f 1).toReal ^ a :=
          (ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha.le).symm
      _ = f 1 ^ a := by rw [ENNReal.ofReal_toReal (hfin 1 zero_le_one)]

lemma setLIntegral_expPass_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) {q : ℝ} (hq : 0 ≤ q) (c : ℝ) (S : Set Ω) :
    ∫⁻ ω in S, expPass X q c ω ∂P ≤ 1 := by
  calc ∫⁻ ω in S, expPass X q c ω ∂P ≤ ∫⁻ _ in S, 1 ∂P := by
        refine lintegral_mono fun ω => ?_
        refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
        have := mul_nonneg hq (NNReal.coe_nonneg (pass X c ω))
        linarith
    _ = P S := by rw [lintegral_one, Measure.restrict_apply_univ]
    _ ≤ 1 := prob_le_one

theorem laplace_rpow {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 ≤ q) {a : ℝ} (ha : 0 < a) :
    ∫⁻ ω in {ω | ∃ t, a < X t ω}, expPass X q a ω ∂P =
      (∫⁻ ω in {ω | ∃ t, 1 < X t ω}, expPass X q 1 ω ∂P) ^ a :=
  cauchy_ennreal (fun c => ∫⁻ ω in {ω | ∃ t, c < X t ω}, expPass X q c ω ∂P)
    (fun _ _ ha hb => laplace_mult 𝓕 P X hX ha hb hq)
    (fun c _ => setLIntegral_expPass_le_one P X hq c _) a ha

end Avram2004.Markov92562e40


