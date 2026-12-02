-- Prove2me | solution 1 for SkipListConc.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:53:08.949355+00:00
-- url     : https://prove2.me/submissions/80c69999-5db3-476f-a028-3c5545041bf9

import Mathlib
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_1f.hex_14.Def_SkipListConc_traj
import Definitions.hex_5b.hex_de.Def_SkipListConc_truncTraj
import Definitions.hex_8e.hex_ba.Def_SkipListConc_levelInfo
import Theorems.hex_53.hex_ad.Thm_SkipListConc_lemma_3_2

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L36

open SkipListConc

lemma prod_inv_mul {ι : Type*} (s : Finset ι) (a b : ι → ENNReal) (ha0 : ∀ i, a i ≠ 0)
    (hat : ∀ i, a i ≠ ⊤) :
    (∏ i ∈ s, a i)⁻¹ * ∏ i ∈ s, b i = ∏ i ∈ s, (a i)⁻¹ * b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      ENNReal.mul_inv (Or.inl (ha0 i)) (Or.inl (hat i)), ← ih]
    ring

lemma cond_family {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ι → MeasurableSpace Ω) (hle : ∀ i, B i ≤ mΩ) (hB : iIndep B P) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet[B i] (A i)) (h0 : P (⋂ i, A i) ≠ 0) :
    (∀ i E, MeasurableSet[B i] E → ProbabilityTheory.cond P (⋂ z, A z) E =
        ProbabilityTheory.cond P (A i) E) ∧
      iIndep B (ProbabilityTheory.cond P (⋂ z, A z)) := by
  have hAm : ∀ i, MeasurableSet (A i) := fun i => hle i _ (hA i)
  have hA0m : MeasurableSet (⋂ i, A i) := MeasurableSet.iInter hAm
  have hprod : P (⋂ i, A i) = ∏ i, P (A i) := hB.meas_iInter hA
  have hne : ∀ i, P (A i) ≠ 0 := by
    intro i
    rw [hprod] at h0
    exact fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hnt : ∀ i, P (A i) ≠ ⊤ := fun i => measure_ne_top _ _
  have part1 : ∀ i E, MeasurableSet[B i] E → ProbabilityTheory.cond P (⋂ z, A z) E =
        ProbabilityTheory.cond P (A i) E := by
    intro i E hE
    have hEm : MeasurableSet E := hle i _ hE
    have hG : ∀ z, MeasurableSet[B z] (Function.update A i (A i ∩ E) z) := by
      intro z
      by_cases hz : z = i
      · subst hz; rw [Function.update_self]; exact (hA z).inter hE
      · rw [Function.update_of_ne hz]; exact hA z
    have hset : (⋂ z, Function.update A i (A i ∩ E) z) = (⋂ z, A z) ∩ E := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨fun z => ?_, ?_⟩
        · by_cases hz : z = i
          · subst hz; have := h z; rw [Function.update_self] at this; exact this.1
          · have := h z; rwa [Function.update_of_ne hz] at this
        · have := h i; rw [Function.update_self] at this; exact this.2
      · rintro ⟨h1, h2⟩ z
        by_cases hz : z = i
        · subst hz; rw [Function.update_self]; exact ⟨h1 z, h2⟩
        · rw [Function.update_of_ne hz]; exact h1 z
    have h1 : P ((⋂ z, A z) ∩ E) = P (A i ∩ E) * ∏ z ∈ Finset.univ.erase i, P (A z) := by
      rw [← hset, hB.meas_iInter hG]
      have : (fun z => P (Function.update A i (A i ∩ E) z)) =
          Function.update (fun z => P (A z)) i (P (A i ∩ E)) := by
        funext z
        by_cases hz : z = i
        · subst hz; simp
        · simp [Function.update_of_ne hz]
      rw [this, Finset.prod_update_of_mem (Finset.mem_univ i)]
      congr 1
      rw [Finset.sdiff_singleton_eq_erase]
    have h2 : P (⋂ z, A z) = P (A i) * ∏ z ∈ Finset.univ.erase i, P (A z) := by
      rw [hprod]
      exact (Finset.mul_prod_erase Finset.univ (fun z => P (A z)) (Finset.mem_univ i)).symm
    have hR0 : ∏ z ∈ Finset.univ.erase i, P (A z) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun z _ => hne z)
    have hRt : ∏ z ∈ Finset.univ.erase i, P (A z) ≠ ⊤ :=
      ENNReal.prod_ne_top (fun z _ => hnt z)
    rw [ProbabilityTheory.cond_apply hA0m, ProbabilityTheory.cond_apply (hAm i), h1, h2,
      ENNReal.mul_inv (Or.inl (hne i)) (Or.inl (hnt i)), mul_assoc]
    congr 1
    rw [mul_comm (P (A i ∩ E)) _, ← mul_assoc, ENNReal.inv_mul_cancel hR0 hRt, one_mul]
  refine ⟨part1, ?_⟩
  have hprob : IsProbabilityMeasure (ProbabilityTheory.cond P (⋂ z, A z)) := by
    have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite (μ := P) h0 (measure_ne_top _ _)
    exact this
  rw [iIndep_iff]
  intro s f hf
  have hfm : ∀ i ∈ s, MeasurableSet (f i) := fun i hi => hle i _ (hf i hi)
  let G : ι → Set Ω := fun z => A z ∩ (if z ∈ s then f z else Set.univ)
  have hG : ∀ z, MeasurableSet[B z] (G z) := by
    intro z
    by_cases hz : z ∈ s
    · simp only [G, hz, if_true]; exact (hA z).inter (hf z hz)
    · simp only [G, hz, if_false, Set.inter_univ]; exact hA z
  have hset : (⋂ z, G z) = (⋂ z, A z) ∩ ⋂ i ∈ s, f i := by
    ext ω
    simp only [G, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun z => (h z).1, fun i hi => ?_⟩
      have := (h i).2; rwa [if_pos hi] at this
    · rintro ⟨h1, h2⟩ z
      refine ⟨h1 z, ?_⟩
      by_cases hz : z ∈ s
      · rw [if_pos hz]; exact h2 z hz
      · rw [if_neg hz]; trivial
  have hmeasI : MeasurableSet (⋂ i ∈ s, f i) := Finset.measurableSet_biInter s hfm
  rw [ProbabilityTheory.cond_apply hA0m, ← hset, hB.meas_iInter hG, hprod,
    prod_inv_mul Finset.univ (fun z => P (A z)) (fun z => P (G z)) hne hnt]
  have hone : ∀ z ∈ (Finset.univ : Finset ι), z ∉ s → (P (A z))⁻¹ * P (G z) = 1 := by
    intro z _ hz
    simp only [G, hz, if_false, Set.inter_univ]
    exact ENNReal.inv_mul_cancel (hne z) (hnt z)
  rw [← Finset.prod_subset (Finset.subset_univ s) hone]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [part1 i (f i) (hf i hi), ProbabilityTheory.cond_apply (hAm i)]
  simp only [G, hi, if_true]

lemma geom_sum (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal (q * (1 - q) ^ k) = 1 := by
  have hs : Summable (fun k : ℕ => q * (1 - q) ^ k) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by linarith) (by linarith)]
  have : q * (1 - (1 - q))⁻¹ = 1 := by rw [sub_sub_cancel]; exact mul_inv_cancel₀ hq0.ne'
  rw [this]; simp

lemma geom0_prob' (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : IsProbabilityMeasure (geom0 p) := by
  refine ⟨?_⟩
  unfold geom0
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have := geom_sum (1 - p) (by linarith) (by linarith)
  simp only [sub_sub_cancel] at this
  simpa using this

noncomputable def F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : ℕ :=
  if w.1 ≤ p ^ c then c + ((w.2.1 c : ℕ) + 1) + w.2.2 else c

lemma measF_slice (p : ℝ) (K : ℕ) (c : ℕ) : Measurable (F p (K := K) c) := by
  unfold F
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
  have h1 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => ((w.2.1 c : ℕ) + 1)) :=
    (measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
      ((measurable_pi_apply c).comp (measurable_fst.comp measurable_snd))
  exact (measurable_const.add h1).add (measurable_snd.comp measurable_snd)

lemma measF {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (K : ℕ) (A : Ω → ℕ)
    (W : Ω → ℝ × (ℕ → Fin K) × ℕ) (hA : Measurable A) (hW : Measurable W) :
    Measurable (fun ω => F p (A ω) (W ω)) := by
  have : Measurable (fun q : ℕ × (ℝ × (ℕ → Fin K) × ℕ) => F p q.1 q.2) :=
    measurable_from_prod_countable_right (fun c => measF_slice p K c)
  exact this.comp (hA.prodMk hW)

lemma height_succ (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (i : ℕ) (ω : Ω) :
    height p ξ x (i + 2) ω = F p (height p ξ x (i + 1) ω) (ξ (x, i + 2) ω) := by
  simp only [height, F]

lemma height_meas {Ω : Type*} [m : MeasurableSpace Ω] (p : ℝ) {K : ℕ} {α : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (i : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ i → Measurable (ξ (x, k))) : Measurable (height p ξ x i) := by
  induction i with
  | zero => exact measurable_const
  | succ n ih =>
    rcases n with _ | n
    · have h1 := h 1 le_rfl le_rfl
      have h2 : Measurable (fun w : ℝ × (ℕ → Fin K) × ℕ => (((w.2.1 0 : ℕ) + 1) + w.2.2)) :=
        ((measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).add
          (measurable_snd.comp measurable_snd)
      exact h2.comp h1
    · have h1 := ih (fun k hk1 hk2 => h k hk1 (by omega))
      have h2 := h (n + 2) (by omega) le_rfl
      have := measF p K _ _ h1 h2
      have e : height p ξ x (n + 1 + 1) = fun ω => F p (height p ξ x (n + 1) ω) (ξ (x, n + 2) ω) := by
        funext ω; exact height_succ p ξ x n ω
      rw [e]; exact this

/-- gate law -/
lemma gate_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic (p ^ c)) = ENNReal.ofReal (p ^ c) := by
  rw [Measure.restrict_apply measurableSet_Iic]
  have h0 : 0 ≤ p ^ c := by positivity
  have h1 : p ^ c ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have : Set.Iic (p ^ c) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (p ^ c) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
  rw [this, Real.volume_Icc]; simp


lemma le_F (p : ℝ) {K : ℕ} (c : ℕ) (w : ℝ × (ℕ → Fin K) × ℕ) : c ≤ F p c w := by
  unfold F; split_ifs <;> omega

lemma height_mono (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) : Monotone (fun j => height p ξ x j ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | n
  · simp only [height]; omega
  · show height p ξ x (n + 1) ω ≤ height p ξ x (n + 2) ω
    rw [height_succ]; exact le_F p _ _

lemma height_pos (p : ℝ) {K : ℕ} {α Ω : Type*} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (x : α) (ω : Ω) (j : ℕ) : 1 ≤ height p ξ x j ω := by
  have := height_mono p ξ x ω (Nat.zero_le j)
  simpa [height] using this

def Sx {α : Type*} (x : α) (j : ℕ) : Set (α × ℕ) := {i | i.1 = x ∧ 1 ≤ i.2 ∧ i.2 ≤ j}

noncomputable def Mset {α Ω : Type*} {K : ℕ} (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (S : Set (α × ℕ)) : MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (ξ i) inferInstance

lemma Mset_le {α Ω : Type*} [mΩ : MeasurableSpace Ω] {K : ℕ}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hmeas : ∀ i, Measurable (ξ i))
    (S : Set (α × ℕ)) : Mset ξ S ≤ mΩ :=
  iSup₂_le fun i _ => (hmeas i).comap_le

lemma Mset_mono {α Ω : Type*} {K : ℕ}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) {S T : Set (α × ℕ)} (h : S ⊆ T) :
    Mset ξ S ≤ Mset ξ T :=
  iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : i ∈ T) =>
    MeasurableSpace.comap (ξ i) inferInstance) i (h hi)

lemma meas_xi_M {α Ω : Type*} {K : ℕ}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) {S : Set (α × ℕ)} {i : α × ℕ} (hi : i ∈ S) :
    Measurable[Mset ξ S] (ξ i) :=
  Measurable.mono (comap_measurable (ξ i))
    (le_iSup₂ (f := fun i (_ : i ∈ S) => MeasurableSpace.comap (ξ i) inferInstance) i hi) le_rfl

lemma height_meas_M (p : ℝ) {α Ω : Type*} {K : ℕ}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (j j' : ℕ) (h : j ≤ j') :
    Measurable[Mset ξ (Sx x j')] (height p ξ x j) := by
  refine @height_meas Ω (Mset ξ (Sx x j')) p K α ξ x j ?_
  intro k hk1 hk2
  exact meas_xi_M ξ (show (x, k) ∈ Sx x j' from ⟨rfl, hk1, by omega⟩)

lemma indep_sigma {α Ω : Type*} [mΩ : MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hmeas : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P) (x : α) (j : ℕ) :
    Indep (Mset ξ (Sx x j)) (MeasurableSpace.comap (ξ (x, j + 1)) inferInstance) P := by
  have hm : iIndep (fun i => MeasurableSpace.comap (ξ i) (inferInstance : MeasurableSpace _)) P := hind
  have hle : ∀ i, MeasurableSpace.comap (ξ i) (inferInstance : MeasurableSpace _) ≤ mΩ :=
    fun i => (hmeas i).comap_le
  have hST : Disjoint (Sx x j) ({(x, j + 1)} : Set (α × ℕ)) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨h1, h2, h3⟩ h4
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h4
    simp only at h3
    omega
  have hI := indep_iSup_of_disjoint hle hm hST
  have hT : (⨆ i ∈ ({(x, j + 1)} : Set (α × ℕ)),
      MeasurableSpace.comap (ξ i) (inferInstance : MeasurableSpace _)) =
      MeasurableSpace.comap (ξ (x, j + 1)) inferInstance := by simp
  rw [hT] at hI
  exact hI


lemma indepB {α Ω : Type*} [DecidableEq α] [mΩ : MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P]
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (hmeas : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P) (σ : List α) :
    iIndep (fun y : σ.toFinset => Mset ξ (Sx (y : α) (σ.count (y : α)))) P := by
  have hm : iIndep (fun i => MeasurableSpace.comap (ξ i) (inferInstance : MeasurableSpace _)) P :=
    hind
  have hle : ∀ i, MeasurableSpace.comap (ξ i) (inferInstance : MeasurableSpace _) ≤ mΩ :=
    fun i => (hmeas i).comap_le
  rw [iIndep_iff]
  intro s f hf
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, MeasurableSet[Mset ξ (Sx (i : α) (σ.count (i : α)))] (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih hf']
    let U : Set (α × ℕ) := {i | ∃ z ∈ s, i ∈ Sx (z : α) (σ.count (z : α))}
    have hdisj : Disjoint (Sx (a : α) (σ.count (a : α))) U := by
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨h1, h2, h3⟩ ⟨z, hz, h4, h5, h6⟩
      simp only at h1 h4
      have : (z : α) = (a : α) := h4.symm.trans h1
      have hza : z = a := Subtype.ext this
      exact ha (hza ▸ hz)
    have hI := indep_iSup_of_disjoint hle hm hdisj
    have h1 : MeasurableSet[Mset ξ (Sx (a : α) (σ.count (a : α)))] (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : MeasurableSet[Mset ξ U] (⋂ i ∈ s, f i) := by
      refine @Finset.measurableSet_biInter _ _ (Mset ξ U) _ s (fun z hz => ?_)
      have hsub : Sx (z : α) (σ.count (z : α)) ⊆ U := fun i hi => ⟨z, hz, hi⟩
      exact Mset_mono ξ hsub _ (hf' z hz)
    exact (Indep_iff _ _ _).1 hI _ _ h1 h2


lemma tail_hazard {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsFiniteMeasure Q]
    (p : ℝ) (hp0 : 0 < p) (X : Ω' → ℕ) (hX : Measurable X)
    (hth : IsThick p (fun r => (Q {ω | X ω = r}).toReal)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ENNReal.ofReal p * Q {ω | ℓ ≤ X ω} ≤ Q {ω | ℓ + 1 ≤ X ω} := by
  have hmeas : ∀ r : ℕ, MeasurableSet {ω | X ω = r} :=
    fun r => hX (measurableSet_singleton r)
  have hdisj : ∀ s : ℕ, Pairwise (Function.onFun Disjoint
      fun r : ℕ => {ω | X ω = s + r}) := by
    intro s a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro q h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    exact hab (by omega)
  have hunion : ∀ s : ℕ, Q {ω | s ≤ X ω} = ∑' r : ℕ, Q {ω | X ω = s + r} := by
    intro s
    have : {ω | s ≤ X ω} = ⋃ r : ℕ, {ω | X ω = s + r} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h; exact ⟨X ω - s, by omega⟩
      · rintro ⟨r, hr⟩; omega
    rw [this, measure_iUnion (hdisj s) (fun r => hmeas _)]
  have hstep : ∀ r : ℕ, ENNReal.ofReal p * Q {ω | X ω = ℓ + r} ≤ Q {ω | X ω = ℓ + 1 + r} := by
    intro r
    have h1 := hth.2.2.2.2.2 (ℓ + r + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have e1 : Q {ω | X ω = ℓ + r} = ENNReal.ofReal (Q {ω | X ω = ℓ + r}).toReal := by
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have e2 : Q {ω | X ω = ℓ + 1 + r} = ENNReal.ofReal (Q {ω | X ω = ℓ + r + 1}).toReal := by
      have : ℓ + 1 + r = ℓ + r + 1 := by omega
      rw [this, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [e1, e2, ← ENNReal.ofReal_mul hp0.le]
    exact ENNReal.ofReal_le_ofReal h1
  rw [hunion ℓ, hunion (ℓ + 1), ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum hstep

lemma R_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} (μJ : Measure (ℕ → Fin K))
    [IsProbabilityMeasure μJ] (c s : ℕ) (h : c < s) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (μJ.prod (geom0 p))) {w | s ≤ F p c w} =
      ENNReal.ofReal (p ^ c) *
        (μJ.prod (geom0 p)) {q | s - c ≤ ((q.1 c : ℕ) + 1) + q.2} := by
  have : {w : ℝ × (ℕ → Fin K) × ℕ | s ≤ F p c w} =
      Set.Iic (p ^ c) ×ˢ {q : (ℕ → Fin K) × ℕ | s - c ≤ ((q.1 c : ℕ) + 1) + q.2} := by
    ext w
    simp only [F, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Iic]
    split_ifs with h1
    · simp only [h1, true_and]; omega
    · simp only [h1, false_and, iff_false]; omega
  rw [this, Measure.prod_prod, gate_le p hp0 hp1]


lemma keyK (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hξ : IsPromotionNoise p K μJ P ξ)
    (hth1 : ∀ x, IsThick p (heightPMF P p ξ x 1))
    (hthΔ : ∀ c : ℕ, 1 ≤ c → IsThick p (incrementPMF p μJ c))
    (x : α) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j1 : ℕ) (hj1 : 1 ≤ j1) (ω₀ : Ω)
    (hlt : ∀ j, 1 ≤ j → j < j1 → height p ξ x j ω₀ < ℓ) :
    ENNReal.ofReal p *
        P ({ω | ∀ j, 1 ≤ j → j < j1 → height p ξ x j ω = height p ξ x j ω₀} ∩
          {ω | ℓ ≤ height p ξ x j1 ω}) ≤
      P ({ω | ∀ j, 1 ≤ j → j < j1 → height p ξ x j ω = height p ξ x j ω₀} ∩
          {ω | ℓ + 1 ≤ height p ξ x j1 ω}) := by
  have hP := hξ.isProbabilityMeasure
  have hμ := hξ.isProbabilityMeasure_jump
  have hg := geom0_prob' p hp0 hp1
  have hU : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hH : ∀ j, Measurable (height p ξ x j) :=
    fun j => height_meas p ξ x j (fun k _ _ => hξ.measurable _)
  obtain ⟨i, hi⟩ | rfl : (∃ i, j1 = i + 2) ∨ j1 = 1 := by
    rcases j1 with _ | _ | i
    · omega
    · right; rfl
    · left; exact ⟨i, rfl⟩
  · -- j1 = i + 2
    subst hi
    set c := height p ξ x (i + 1) ω₀ with hc
    have hclt : c < ℓ := hlt (i + 1) (by omega) (by omega)
    have hc1 : 1 ≤ c := height_pos p ξ x ω₀ (i + 1)
    set Hst := {ω | ∀ j, 1 ≤ j → j < i + 2 → height p ξ x j ω = height p ξ x j ω₀} with hHst
    have hHm : MeasurableSet[Mset ξ (Sx x (i + 1))] Hst := by
      have e : Hst = ⋂ j ∈ Finset.Ico 1 (i + 2), {ω | height p ξ x j ω = height p ξ x j ω₀} := by
        ext ω
        simp only [hHst, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_Ico, and_imp]
      rw [e]
      refine @Finset.measurableSet_biInter _ _ (Mset ξ (Sx x (i + 1))) _ _ (fun j hj => ?_)
      have := Finset.mem_Ico.1 hj
      exact (height_meas_M p ξ x j (i + 1) (by omega)) (measurableSet_singleton _)
    have hind := indep_sigma P ξ hξ.measurable hξ.indep x (i + 1)
    have hF : ∀ s : ℕ, Hst ∩ {ω | s ≤ height p ξ x (i + 2) ω} =
        Hst ∩ (ξ (x, i + 2)) ⁻¹' {w | s ≤ F p c w} := by
      intro s
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := h1 (i + 1) (by omega) (by omega)
        rwa [height_succ, this] at h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := h1 (i + 1) (by omega) (by omega)
        rwa [height_succ, this]
    have hprod : ∀ s : ℕ, P (Hst ∩ {ω | s ≤ height p ξ x (i + 2) ω}) =
        P Hst * ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (μJ.prod (geom0 p)))
          {w | s ≤ F p c w} := by
      intro s
      rw [hF s]
      have hCm : MeasurableSet {w : ℝ × (ℕ → Fin K) × ℕ | s ≤ F p c w} :=
        (measF_slice p K c) measurableSet_Ici
      have h1 := (Indep_iff _ _ _).1 hind Hst ((ξ (x, i + 2)) ⁻¹' {w | s ≤ F p c w}) hHm
        ⟨_, hCm, rfl⟩
      rw [h1, ← hξ.law (x, i + 2), Measure.map_apply (hξ.measurable _) hCm]
    rw [hprod ℓ, hprod (ℓ + 1), R_ge p hp0 hp1 μJ c ℓ hclt, R_ge p hp0 hp1 μJ c (ℓ + 1) (by omega)]
    have hX : Measurable (fun q : (ℕ → Fin K) × ℕ => ((q.1 c : ℕ) + 1) + q.2) :=
      ((measurable_from_top (f := fun i : Fin K => (i : ℕ) + 1)).comp
        ((measurable_pi_apply c).comp measurable_fst)).add measurable_snd
    have hQ := tail_hazard (μJ.prod (geom0 p)) p hp0 _ hX (hthΔ c hc1) (ℓ - c) (by omega)
    have e : ℓ + 1 - c = ℓ - c + 1 := by omega
    rw [e]
    calc ENNReal.ofReal p * (P Hst * (ENNReal.ofReal (p ^ c) *
          (μJ.prod (geom0 p)) {q | ℓ - c ≤ ((q.1 c : ℕ) + 1) + q.2}))
        = P Hst * ENNReal.ofReal (p ^ c) * (ENNReal.ofReal p *
          (μJ.prod (geom0 p)) {q | ℓ - c ≤ ((q.1 c : ℕ) + 1) + q.2}) := by ring
      _ ≤ P Hst * ENNReal.ofReal (p ^ c) *
          (μJ.prod (geom0 p)) {q | ℓ - c + 1 ≤ ((q.1 c : ℕ) + 1) + q.2} := by gcongr
      _ = _ := by ring
  · -- j1 = 1
    have hHst : {ω | ∀ j, 1 ≤ j → j < 1 → height p ξ x j ω = height p ξ x j ω₀} = Set.univ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; intro j h1 h2; omega
    rw [hHst, Set.univ_inter, Set.univ_inter]
    exact tail_hazard P p hp0 _ (hH 1) (hth1 x) ℓ hℓ


lemma single (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hξ : IsPromotionNoise p K μJ P ξ)
    (hth1 : ∀ x, IsThick p (heightPMF P p ξ x 1))
    (hthΔ : ∀ c : ℕ, 1 ≤ c → IsThick p (incrementPMF p μJ c))
    (x : α) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (f : ℕ) (w : Fin (f + 1) → ℕ) (j₀ : ℕ) (hj1 : 1 ≤ j₀)
    (hjf : j₀ ≤ f) (hw : w ⟨j₀, by omega⟩ = ℓ)
    (hD : P {ω | (fun j : Fin (f + 1) => min (height p ξ x (j : ℕ) ω) ℓ) = w} ≠ 0) :
    ENNReal.ofReal p ≤ ProbabilityTheory.cond P
      {ω | (fun j : Fin (f + 1) => min (height p ξ x (j : ℕ) ω) ℓ) = w}
      {ω | ℓ + 1 ≤ height p ξ x j₀ ω} := by
  classical
  have hP := hξ.isProbabilityMeasure
  have hH : ∀ j, Measurable (height p ξ x j) :=
    fun j => height_meas p ξ x j (fun k _ _ => hξ.measurable _)
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hD
  have hw0 : ∀ j : Fin (f + 1), min (height p ξ x (j : ℕ) ω₀) ℓ = w j :=
    fun j => congrFun hω₀ j
  have hex : ∃ j, 1 ≤ j ∧ j ≤ j₀ ∧ min (height p ξ x j ω₀) ℓ = ℓ :=
    ⟨j₀, hj1, le_rfl, (hw0 ⟨j₀, by omega⟩).trans hw⟩
  set j1 := Nat.find hex with hj1def
  have hspec := Nat.find_spec hex
  rw [← hj1def] at hspec
  obtain ⟨hs1, hs2, hs3⟩ := hspec
  have hlt : ∀ j, 1 ≤ j → j < j1 → height p ξ x j ω₀ < ℓ := by
    intro j h1 h2
    by_contra hcon
    have hmin : min (height p ξ x j ω₀) ℓ = ℓ := by omega
    exact Nat.find_min hex h2 ⟨h1, by omega, hmin⟩
  set Hst := {ω | ∀ j, 1 ≤ j → j < j1 → height p ξ x j ω = height p ξ x j ω₀} with hHst
  have hDeq : {ω | (fun j : Fin (f + 1) => min (height p ξ x (j : ℕ) ω) ℓ) = w} =
      Hst ∩ {ω | ℓ ≤ height p ξ x j1 ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hHst]
    constructor
    · intro hω
      have hω' : ∀ j : Fin (f + 1), min (height p ξ x (j : ℕ) ω) ℓ = w j :=
        fun j => congrFun hω j
      refine ⟨fun j h1 h2 => ?_, ?_⟩
      · have e1 := hω' ⟨j, by omega⟩
        have e2 := hw0 ⟨j, by omega⟩
        have := hlt j h1 h2
        simp only at e1 e2
        omega
      · have e1 := hω' ⟨j1, by omega⟩
        have e2 := hw0 ⟨j1, by omega⟩
        simp only at e1 e2
        omega
    · rintro ⟨hHs, hl⟩
      funext j
      show min (height p ξ x (j : ℕ) ω) ℓ = w j
      rw [← hw0 j]
      show min (height p ξ x (j : ℕ) ω) ℓ = min (height p ξ x (j : ℕ) ω₀) ℓ
      by_cases hj0 : (j : ℕ) = 0
      · rw [hj0]; simp [height]
      · by_cases hjl : (j : ℕ) < j1
        · rw [hHs j (by omega) hjl]
        · have m1 := height_mono p ξ x ω (show j1 ≤ (j : ℕ) by omega)
          have m2 := height_mono p ξ x ω₀ (show j1 ≤ (j : ℕ) by omega)
          simp only at m1 m2
          omega
  have hkey := keyK p hp0 hp1 P μJ ξ hξ hth1 hthΔ x ℓ hℓ j1 hs1 ω₀ hlt
  rw [← hDeq] at hkey
  have hsub : (Hst ∩ {ω | ℓ + 1 ≤ height p ξ x j1 ω}) ⊆
      {ω | (fun j : Fin (f + 1) => min (height p ξ x (j : ℕ) ω) ℓ) = w} ∩
        {ω | ℓ + 1 ≤ height p ξ x j₀ ω} := by
    rintro ω ⟨h1, h2⟩
    simp only [Set.mem_setOf_eq] at h2
    refine ⟨?_, ?_⟩
    · rw [hDeq]; exact ⟨h1, by simp only [Set.mem_setOf_eq]; omega⟩
    · have := height_mono p ξ x ω hs2
      simp only [Set.mem_setOf_eq] at this ⊢
      omega
  have hmono := measure_mono (μ := P) hsub
  have hfin : P {ω | (fun j : Fin (f + 1) => min (height p ξ x (j : ℕ) ω) ℓ) = w} ≠ ⊤ :=
    measure_ne_top _ _
  have hEm : MeasurableSet {ω | ℓ + 1 ≤ height p ξ x j₀ ω} := hH j₀ measurableSet_Ici
  rw [ProbabilityTheory.cond_apply' hEm]
  calc ENNReal.ofReal p = (P {ω | (fun j : Fin (f + 1) => min (height p ξ x (j : ℕ) ω) ℓ) = w})⁻¹ *
        (P {ω | (fun j : Fin (f + 1) => min (height p ξ x (j : ℕ) ω) ℓ) = w} *
          ENNReal.ofReal p) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hD hfin, one_mul]
    _ ≤ _ := by
      gcongr
      rw [mul_comm]; exact hkey.trans hmono


lemma meas_trunc {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (H : Fin n → Ω → ℕ)
    (hH : ∀ j, Measurable (H j)) (ℓ : ℕ) : Measurable (fun ω (j : Fin n) => min (H j ω) ℓ) :=
  measurable_pi_iff.2 (fun j => (hH j).min measurable_const)

lemma meas_pi' {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (H : Fin n → Ω → ℕ)
    (hH : ∀ j, Measurable (H j)) : Measurable (fun ω (j : Fin n) => H j ω) :=
  measurable_pi_iff.2 hH

end SkipListConc.Dev.L36

namespace SkipListConc

theorem chk_lemma_3_6 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) (hK : 1 ≤ K)
    {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω] (P : Measure Ω)
    (μJ : Measure (ℕ → Fin K)) (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ)
    (hξ : IsPromotionNoise p K μJ P ξ) (σ : List α) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (∀ (y : σ.toFinset) (j : Fin (σ.count (y : α) + 1)) (ℓ' : ℕ), ℓ' ≤ ℓ →
        ∃ g : ((z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) → Prop,
          ∀ ω, (ℓ' ≤ height p ξ (y : α) j ω ↔ g (levelInfo p ξ σ ℓ ω))) ∧
      (∀ v : (z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ,
        P (levelInfo p ξ σ ℓ ⁻¹' {v}) ≠ 0 →
          iIndepFun (fun y : σ.toFinset => traj p ξ σ y)
              (ProbabilityTheory.cond P (levelInfo p ξ σ ℓ ⁻¹' {v})) ∧
            ∀ y : σ.toFinset,
              (ProbabilityTheory.cond P (levelInfo p ξ σ ℓ ⁻¹' {v})).map (traj p ξ σ y) =
                (ProbabilityTheory.cond P (truncTraj p ξ σ ℓ y ⁻¹' {v y})).map
                  (traj p ξ σ y)) ∧
      ∀ (y : σ.toFinset) (j₀ : Fin (σ.count (y : α) + 1)), 1 ≤ (j₀ : ℕ) →
        ∀ v : (z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ,
          P (levelInfo p ξ σ ℓ ⁻¹' {v}) ≠ 0 → v y j₀ = ℓ →
            ENNReal.ofReal p ≤
              ProbabilityTheory.cond P (levelInfo p ξ σ ℓ ⁻¹' {v})
                {ω | ℓ + 1 ≤ height p ξ (y : α) j₀ ω} := by
  have hP := hξ.isProbabilityMeasure
  have hth1 : ∀ x, IsThick p (heightPMF P p ξ x 1) :=
    fun x => (lemma_3_2.{0, _, _} p hp0 hp1).2.2 K hK P μJ ξ hξ x
  have hthΔ : ∀ c : ℕ, 1 ≤ c → IsThick p (incrementPMF p μJ c) :=
    fun c hc => (lemma_3_2.{0, 0, 0} p hp0 hp1).2.1 K hK μJ hξ.isProbabilityMeasure_jump c hc
  let B : σ.toFinset → MeasurableSpace Ω :=
    fun y => Dev.L36.Mset ξ (Dev.L36.Sx (y : α) (σ.count (y : α)))
  have hBle : ∀ y, B y ≤ ‹MeasurableSpace Ω› := fun y => Dev.L36.Mset_le ξ hξ.measurable _
  have hBind : iIndep B P := Dev.L36.indepB P ξ hξ.measurable hξ.indep σ
  have hHB : ∀ (y : σ.toFinset) (j : Fin (σ.count (y : α) + 1)),
      Measurable[B y] (height p ξ (y : α) j) := fun y j =>
    Dev.L36.height_meas_M p ξ (y : α) j (σ.count (y : α)) (Nat.lt_succ_iff.1 j.2)
  have hTrunc : ∀ y, Measurable[B y] (truncTraj p ξ σ ℓ y) := fun y =>
    @Dev.L36.meas_trunc Ω (B y) _ (fun j => height p ξ (y : α) j) (hHB y) ℓ
  have hTraj : ∀ y, Measurable[B y] (traj p ξ σ y) := fun y =>
    @Dev.L36.meas_pi' Ω (B y) _ (fun j => height p ξ (y : α) j) (hHB y)
  refine ⟨?_, ?_, ?_⟩
  · intro y j ℓ' hℓ'
    refine ⟨fun u => ℓ' ≤ u y j, fun ω => ?_⟩
    show ℓ' ≤ height p ξ (y : α) j ω ↔ ℓ' ≤ min (height p ξ (y : α) j ω) ℓ
    omega
  · intro v hv
    let A : σ.toFinset → Set Ω := fun y => truncTraj p ξ σ ℓ y ⁻¹' {v y}
    have hA : ∀ y, MeasurableSet[B y] (A y) := fun y => (hTrunc y) (measurableSet_singleton _)
    have hset : levelInfo p ξ σ ℓ ⁻¹' {v} = ⋂ y, A y := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, A]
      constructor
      · intro h y; exact congrFun h y
      · intro h; funext y; exact h y
    rw [hset] at hv ⊢
    obtain ⟨h1, h2⟩ := Dev.L36.cond_family P B hBle hBind A hA hv
    refine ⟨(iIndepFun_iff_iIndep (fun y => inferInstance) _ _).2 ?_, ?_⟩
    · rw [iIndep_iff]
      intro s g hg
      exact (iIndep_iff _ _).1 h2 s (fun i hi => (hTraj i).comap_le _ (hg i hi))
    · intro y
      have hTrajAmb : Measurable (traj p ξ σ y) := (hTraj y).mono (hBle y) le_rfl
      ext C hC
      rw [Measure.map_apply hTrajAmb hC, Measure.map_apply hTrajAmb hC]
      exact h1 y _ (hTraj y hC)
  · intro y j₀ hj0 v hv hvy
    let A : σ.toFinset → Set Ω := fun y => truncTraj p ξ σ ℓ y ⁻¹' {v y}
    have hA : ∀ y, MeasurableSet[B y] (A y) := fun y => (hTrunc y) (measurableSet_singleton _)
    have hset : levelInfo p ξ σ ℓ ⁻¹' {v} = ⋂ y, A y := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, A]
      constructor
      · intro h y; exact congrFun h y
      · intro h; funext y; exact h y
    rw [hset] at hv ⊢
    obtain ⟨h1, h2⟩ := Dev.L36.cond_family P B hBle hBind A hA hv
    have hE : MeasurableSet[B y] {ω | ℓ + 1 ≤ height p ξ (y : α) j₀ ω} :=
      (hHB y j₀) measurableSet_Ici
    rw [h1 y _ hE]
    have hAy : P (A y) ≠ 0 := by
      intro h0
      apply hv
      exact measure_mono_null (Set.iInter_subset A y) h0
    exact Dev.L36.single p hp0 hp1 P μJ ξ hξ hth1 hthΔ (y : α) ℓ hℓ (σ.count (y : α)) (v y)
      j₀ hj0 (Nat.lt_succ_iff.1 j₀.2) hvy hAy

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_3_6 := @SkipListConc.chk_lemma_3_6
