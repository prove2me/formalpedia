-- Prove2me | Definitions.hex_36.hex_fe.Def_PayPersuade_PPA_SQ
-- name    : PayPersuade_PPA_SQ
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:52:52.21435+00:00
-- url     : https://prove2.me/theorems/36fe054d-6a85-5e06-88f5-eaac8d46fc8c
-- title:
--   Paying and Persuading: squeezing construction (Lemma 3)
-- statement:
--   The squeezing construction (Lemma 3 of *Paying and Persuading*, Appendix A), made recursive.
--
--   Let $\sigma$ be a contract satisfying interim IC against a bounded measurable off-path bound $D$ that depends only on the last record, and let `P` be pullback data for $\sigma$ (e.g. the full-information or the garbled pullback). Write $\eta(g')=R(g')-V_R^\sigma(g')$ for the Receiver's gain from switching to the pullback at a history $g'$ and $\bar\eta$ for the expected positive part of $\eta$ tomorrow. Whenever $\sigma$ pays $t>0$ today, the new contract pays
--   $$
--   \hat t=t-\frac{\delta\,p\,\bar\eta}{1-\delta},\qquad p=\min\Big(1,\frac{(1-\delta)t}{\delta\bar\eta}\Big),
--   $$
--   and tomorrow switches to the pullback with probability $p$ (always when $\eta\le0$, with extra transfers making the Receiver indifferent), using the public randomization device split at $p$.
--
--   The proved result (`squeeze`): there is an obedient contract $\sigma'$ with the same Sender value as $\sigma$ such that, almost surely on path, a positive transfer at date $\tau$ is followed at every later date by a pullback experiment, and every experiment of $\sigma'$ is either an experiment of $\sigma$ or a pullback experiment.
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Mathlib
import Definitions.hex_8c.hex_d9.Def_PayPersuade_PPA_Defs
import Definitions.hex_b3.hex_b7.Def_PayPersuade_PPA_BelA
import Definitions.hex_9d.hex_f1.Def_PayPersuade_PPA_BelB
import Definitions.hex_72.hex_57.Def_PayPersuade_PPA_OSD
section
open MeasureTheory Set
namespace PayPersuade
namespace PPA
namespace SQ
noncomputable def splitDraw (p : ℝ) (ω : unitInterval) : unitInterval :=
  if (ω : ℝ) ≤ p then Set.projIcc 0 1 zero_le_one ((ω : ℝ) / p)
  else Set.projIcc 0 1 zero_le_one (((ω : ℝ) - p) / (1 - p))
lemma measurable_splitDraw : Measurable (fun x : ℝ × unitInterval => splitDraw x.1 x.2) := by
  unfold splitDraw
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_fst
  · exact continuous_projIcc.measurable.comp
      ((measurable_subtype_coe.comp measurable_snd).div measurable_fst)
  · exact continuous_projIcc.measurable.comp
      (((measurable_subtype_coe.comp measurable_snd).sub measurable_fst).div
        (measurable_const.sub measurable_fst))
lemma measurable_splitDraw' (p : ℝ) : Measurable (splitDraw p) :=
  measurable_splitDraw.comp (measurable_const.prodMk measurable_id)
lemma measurableSet_le_draw (p : ℝ) : MeasurableSet {ω : unitInterval | (ω : ℝ) ≤ p} :=
  measurableSet_le measurable_subtype_coe measurable_const
lemma law_low (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (volume.restrict {ω : unitInterval | (ω : ℝ) ≤ p}).map (splitDraw p) =
      ENNReal.ofReal p • (volume : Measure unitInterval) := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply (measurable_splitDraw' p) measurableSet_Iic,
    Measure.restrict_apply (measurable_splitDraw' p measurableSet_Iic), Measure.smul_apply,
    unitInterval.volume_Iic, smul_eq_mul]
  rcases hp0.eq_or_lt with h0 | hpos
  · subst h0
    simp only [ENNReal.ofReal_zero, zero_mul]
    refine measure_mono_null (t := Iic (0 : unitInterval)) ?_ (by simp)
    intro ω hω
    simp only [mem_inter_iff, mem_ofPred_eq] at hω
    exact hω.2
  · have hx0 : (0 : ℝ) ≤ p * x := mul_nonneg hp0 x.2.1
    have hx1 : p * x ≤ 1 := by nlinarith [x.2.1, x.2.2]
    have hset : splitDraw p ⁻¹' Iic x ∩ {ω : unitInterval | (ω : ℝ) ≤ p} =
        Iic (⟨p * x, hx0, hx1⟩ : unitInterval) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, splitDraw]
      constructor
      · rintro ⟨h1, h2⟩
        rw [if_pos h2, Set.projIcc_of_mem _ ⟨div_nonneg ω.2.1 hp0, (div_le_one hpos).2 h2⟩]
          at h1
        show (ω : ℝ) ≤ p * x
        have : (ω : ℝ) / p ≤ x := h1
        rwa [div_le_iff₀ hpos, mul_comm] at this
      · intro h
        have h' : (ω : ℝ) ≤ p * x := h
        have h2 : (ω : ℝ) ≤ p := le_trans h' (by nlinarith [x.2.2])
        refine ⟨?_, h2⟩
        rw [if_pos h2, Set.projIcc_of_mem _ ⟨div_nonneg ω.2.1 hp0, (div_le_one hpos).2 h2⟩]
        show (ω : ℝ) / p ≤ x
        rw [div_le_iff₀ hpos, mul_comm]; exact h'
    rw [hset, unitInterval.volume_Iic, ENNReal.ofReal_mul hp0]
lemma law_high (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (volume.restrict {ω : unitInterval | p < (ω : ℝ)}).map (splitDraw p) =
      ENNReal.ofReal (1 - p) • (volume : Measure unitInterval) := by
  have hms : MeasurableSet {ω : unitInterval | p < (ω : ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply (measurable_splitDraw' p) measurableSet_Iic,
    Measure.restrict_apply (measurable_splitDraw' p measurableSet_Iic), Measure.smul_apply,
    unitInterval.volume_Iic, smul_eq_mul]
  rcases hp1.eq_or_lt with h1 | hlt
  · subst h1
    simp only [sub_self, ENNReal.ofReal_zero, zero_mul]
    refine measure_mono_null (t := ∅) ?_ (by simp)
    intro ω hω
    simp only [mem_inter_iff, mem_ofPred_eq] at hω
    exact absurd ω.2.2 (not_le.2 hω.2)
  · have hq : 0 < 1 - p := by linarith
    have hpp : 0 ≤ p := hp0
    have ha1 : p ≤ 1 := hp1
    have hb0 : 0 ≤ p + (1 - p) * x := by nlinarith [x.2.1]
    have hb1 : p + (1 - p) * x ≤ 1 := by nlinarith [x.2.2]
    have hset : splitDraw p ⁻¹' Iic x ∩ {ω : unitInterval | p < (ω : ℝ)} =
        Ioc (⟨p, hpp, ha1⟩ : unitInterval) ⟨p + (1 - p) * x, hb0, hb1⟩ := by
      ext ω
      have hmem : p < (ω : ℝ) → ((ω : ℝ) - p) / (1 - p) ∈ Icc (0 : ℝ) 1 := fun h =>
        ⟨div_nonneg (by linarith) hq.le, (div_le_one hq).2 (by linarith [ω.2.2])⟩
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, mem_Ioc, splitDraw]
      constructor
      · rintro ⟨h1, h2⟩
        rw [if_neg (not_le.2 h2), Set.projIcc_of_mem _ (hmem h2)] at h1
        refine ⟨h2, ?_⟩
        show (ω : ℝ) ≤ p + (1 - p) * x
        have : ((ω : ℝ) - p) / (1 - p) ≤ x := h1
        rw [div_le_iff₀ hq] at this; linarith
      · rintro ⟨h2, h3⟩
        have h2' : p < (ω : ℝ) := h2
        have h3' : (ω : ℝ) ≤ p + (1 - p) * x := h3
        refine ⟨?_, h2'⟩
        rw [if_neg (not_le.2 h2'), Set.projIcc_of_mem _ (hmem h2')]
        show ((ω : ℝ) - p) / (1 - p) ≤ x
        rw [div_le_iff₀ hq]; linarith
    rw [hset, unitInterval.volume_Ioc, ← ENNReal.ofReal_mul hq.le]
    congr 1
    show p + (1 - p) * (x : ℝ) - p = (1 - p) * x
    ring
end SQ
end PPA
end PayPersuade
namespace PayPersuade
namespace PPA
namespace SQ
lemma law_split (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (volume : Measure unitInterval).map (splitDraw p) = volume := by
  have hs := measurableSet_le_draw p
  have e : (volume : Measure unitInterval) =
      volume.restrict {ω : unitInterval | (ω : ℝ) ≤ p} +
        volume.restrict {ω : unitInterval | (ω : ℝ) ≤ p}ᶜ :=
    (Measure.restrict_add_restrict_compl hs).symm
  have hc : {ω : unitInterval | (ω : ℝ) ≤ p}ᶜ = {ω : unitInterval | p < (ω : ℝ)} := by
    ext ω; simp
  conv_lhs => rw [e]
  rw [Measure.map_add _ _ (measurable_splitDraw' p), hc, law_low p hp0 hp1, law_high p hp0 hp1,
    ← add_smul, ← ENNReal.ofReal_add hp0 (by linarith)]
  simp
variable {X : Type*} [MeasurableSpace X]
lemma integral_split (ν : Measure X) [SFinite ν] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : X × unitInterval → ℝ) (hG : Measurable G) :
    ∫ y, G (y.1, splitDraw p y.2) ∂(ν.prod volume) = ∫ y, G y ∂(ν.prod volume) := by
  have hm : Measurable (Prod.map (id : X → X) (splitDraw p)) :=
    measurable_id.prodMap (measurable_splitDraw' p)
  have : (ν.prod (volume : Measure unitInterval)).map (Prod.map id (splitDraw p)) =
      ν.prod volume := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_splitDraw' p), Measure.map_id,
      law_split p hp0 hp1]
  conv_rhs => rw [← this]
  rw [integral_map hm.aemeasurable hG.aestronglyMeasurable]
  rfl
lemma integral_split_low (ν : Measure X) [SFinite ν] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : X × unitInterval → ℝ) (hG : Measurable G) :
    ∫ y, (if ((y.2 : unitInterval) : ℝ) ≤ p then G (y.1, splitDraw p y.2) else 0)
      ∂(ν.prod volume) = p * ∫ y, G y ∂(ν.prod volume) := by
  have hs : MeasurableSet ((univ : Set X) ×ˢ {ω : unitInterval | (ω : ℝ) ≤ p}) :=
    MeasurableSet.univ.prod (measurableSet_le_draw p)
  have e1 : (fun y : X × unitInterval =>
      if ((y.2 : unitInterval) : ℝ) ≤ p then G (y.1, splitDraw p y.2) else 0) =
      ((univ : Set X) ×ˢ {ω : unitInterval | (ω : ℝ) ≤ p}).indicator
        (fun y => G (y.1, splitDraw p y.2)) := by
    funext y
    by_cases h : ((y.2 : unitInterval) : ℝ) ≤ p
    · rw [if_pos h, indicator_of_mem]; exact ⟨mem_univ _, h⟩
    · rw [if_neg h, indicator_of_notMem]; exact fun hm => h hm.2
  rw [e1, integral_indicator hs, ← Measure.prod_restrict, Measure.restrict_univ]
  have hm : Measurable (Prod.map (id : X → X) (splitDraw p)) :=
    measurable_id.prodMap (measurable_splitDraw' p)
  have : (ν.prod (volume.restrict {ω : unitInterval | (ω : ℝ) ≤ p})).map
      (Prod.map id (splitDraw p)) = ENNReal.ofReal p • ν.prod volume := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_splitDraw' p), Measure.map_id,
      law_low p hp0 hp1, Measure.prod_smul_right]
  have h2 : ∫ y, G (y.1, splitDraw p y.2)
      ∂(ν.prod (volume.restrict {ω : unitInterval | (ω : ℝ) ≤ p})) =
      ∫ y, G y ∂((ν.prod (volume.restrict {ω : unitInterval | (ω : ℝ) ≤ p})).map
        (Prod.map id (splitDraw p))) := by
    rw [integral_map hm.aemeasurable hG.aestronglyMeasurable]; rfl
  rw [h2, this, integral_smul_measure, ENNReal.toReal_ofReal hp0, smul_eq_mul]
lemma measure_split_high (ν : Measure X) [SFinite ν] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : Set (X × unitInterval)) (hT : MeasurableSet T) :
    (ν.prod volume) {y | p < ((y.2 : unitInterval) : ℝ) ∧ (y.1, splitDraw p y.2) ∈ T} ≤
      (ν.prod volume) T := by
  have hm : Measurable (Prod.map (id : X → X) (splitDraw p)) :=
    measurable_id.prodMap (measurable_splitDraw' p)
  have hs : MeasurableSet ((univ : Set X) ×ˢ {ω : unitInterval | p < (ω : ℝ)}) :=
    MeasurableSet.univ.prod (measurableSet_lt measurable_const measurable_subtype_coe)
  have e : {y : X × unitInterval | p < ((y.2 : unitInterval) : ℝ) ∧ (y.1, splitDraw p y.2) ∈ T} =
      (Prod.map id (splitDraw p)) ⁻¹' T ∩ ((univ : Set X) ×ˢ {ω : unitInterval | p < (ω : ℝ)}) := by
    ext y; simp [and_comm]; intro _; rfl
  rw [e, ← Measure.restrict_apply (hm hT), ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.map_apply hm hT]
  have : (ν.prod (volume.restrict {ω : unitInterval | p < (ω : ℝ)})).map
      (Prod.map id (splitDraw p)) = ENNReal.ofReal (1 - p) • ν.prod volume := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_splitDraw' p), Measure.map_id,
      law_high p hp0 hp1, Measure.prod_smul_right]
  rw [this, Measure.smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (1 - p) * (ν.prod volume) T ≤ 1 * (ν.prod volume) T := by
        gcongr; exact ENNReal.ofReal_le_one.2 (by linarith)
    _ = _ := one_mul _
end SQ
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
namespace SQ
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
def cut (m : ℕ) {n : ℕ} (h : Hist Θ A S n) : Hist Θ A S m :=
  fun i => h ⟨min (i : ℕ) n, Finset.mem_Iic.2 (min_le_right _ _)⟩
lemma measurable_cut (m n : ℕ) : Measurable (fun h : Hist Θ A S n => cut m h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _
lemma cut_append {n : ℕ} (h : Hist Θ A S n) (r : Rec Θ A S) : cut n (h.append r) = h := by
  funext i
  have hi : (i : ℕ) ≤ n := Finset.mem_Iic.1 i.2
  simp only [cut, Hist.append]
  rw [dif_pos (by simp [hi])]
  congr 1; ext; simp; omega
lemma cut_self {n : ℕ} (h : Hist Θ A S n) : cut n h = h := by
  funext i
  have hi : (i : ℕ) ≤ n := Finset.mem_Iic.1 i.2
  simp only [cut]; congr 1; ext; simp [hi]
lemma cut_cut {m n k : ℕ} (hmn : m ≤ n) (h : Hist Θ A S k) : cut m (cut n h) = cut m h := by
  funext i
  have hi : (i : ℕ) ≤ m := Finset.mem_Iic.1 i.2
  simp only [cut]; congr 1; ext; simp [min_eq_left (hi.trans hmn)]
lemma cut_eq_frestrictLe₂ {m s : ℕ} (hle : m ≤ s) (h : Hist Θ A S s) :
    cut m h = Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) hle h := by
  funext i
  have hi : (i : ℕ) ≤ m := Finset.mem_Iic.1 i.2
  simp only [cut, Preorder.frestrictLe₂_apply]; congr 1; ext; simp [min_eq_left (hi.trans hle)]
lemma append_cut_last {n : ℕ} (h : Hist Θ A S (n + 1)) : (cut n h).append h.last = h := by
  funext i
  simp only [Hist.append, Hist.last, cut]
  by_cases hi : (i : ℕ) ≤ n
  · rw [dif_pos hi]; congr 1; ext; simp; omega
  · rw [dif_neg hi]; congr 1; ext
    have := Finset.mem_Iic.1 i.2
    simp; omega
lemma append_apply_le {n : ℕ} (h : Hist Θ A S n) (r : Rec Θ A S) (i : Finset.Iic (n + 1))
    (hi : (i : ℕ) ≤ n) : h.append r i = h ⟨i, Finset.mem_Iic.2 hi⟩ := by
  simp [Hist.append, hi]
lemma append_apply_last {n : ℕ} (h : Hist Θ A S n) (r : Rec Θ A S) (i : Finset.Iic (n + 1))
    (hi : ¬ (i : ℕ) ≤ n) : h.append r i = r := by
  simp [Hist.append, hi]
lemma cut_extends {m s : ℕ} {hs : Hist Θ A S s} {h : Hist Θ A S m} (he : Extends hs h) :
    cut m hs = h := by
  obtain ⟨hle, rfl⟩ := he
  exact cut_eq_frestrictLe₂ hle hs
noncomputable def modR (p : ℝ) (r : Rec Θ A S) : Rec Θ A S :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2.1, splitDraw p r.2.2.2.2)
lemma measurable_modR : Measurable (fun x : ℝ × Rec Θ A S => modR x.1 x.2) := by
  unfold modR
  refine (measurable_fst.comp measurable_snd).prodMk ?_
  refine (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk ?_
  refine (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk ?_
  refine (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp measurable_snd)))).prodMk ?_
  exact measurable_splitDraw.comp (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
section Data
variable {E : Env Θ A S} {μ₀ : Belief Θ}
variable (σ : Contract E μ₀) (pen : PenalCode Θ A S) {D : (n : ℕ) → Hist Θ A S n → ℝ}
variable (P : PBData E μ₀ σ pen D)
noncomputable def VR (n : ℕ) (g : Hist Θ A S n) : ℝ := recValueAt σ pen RStrategy.obey n g
noncomputable def eta (n : ℕ) (g : Hist Θ A S n) : ℝ := P.R n g - VR σ pen n g
noncomputable def Ttil (n : ℕ) (g : Hist Θ A S n) : ℝ :=
  P.R n g - VR σ pen n g + transferValueAt σ pen n g
noncomputable def qf (n : ℕ) (g : Hist Θ A S n) : ℝ :=
  if eta σ pen P n g < 0 then - eta σ pen P n g / (E.C - Ttil σ pen P n g) else 0
noncomputable def yM (μ : Belief Θ) : Measure (S × unitInterval) :=
  (E.signalKernel μ).prod (volume : Measure unitInterval)
noncomputable def etab (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A) : ℝ :=
  ∫ y, max (eta σ pen P (n + 1) (g.append (z.1, z.2, z.2, y.1, y.2))) 0 ∂(yM (E := E) z.1)
noncomputable def pS (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A) : ℝ :=
  if etab σ pen P n g z = 0 then 1
  else min 1 ((1 - E.δ) * σ.transfer n (g, z) / (E.δ * etab σ pen P n g z))
noncomputable def that (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A) : ℝ :=
  σ.transfer n (g, z) - E.δ * pS σ pen P n g z * etab σ pen P n g z / (1 - E.δ)
noncomputable def Phi : (n : ℕ) → Hist Θ A S n → Hist Θ A S n
  | 0, h => h
  | n + 1, h => (Phi n (cut n h)).append
      (modR (pS σ pen P n (Phi n (cut n h)) (h.last.post, h.last.recAct)) h.last)
def SwitchCond (n : ℕ) (g : Hist Θ A S n) (r : Rec Θ A S) : Prop :=
  eta σ pen P (n + 1) (g.append (modR (pS σ pen P n g (r.post, r.recAct)) r)) ≤ 0 ∨
    ((r.2.2.2.2 : unitInterval) : ℝ) ≤ pS σ pen P n g (r.post, r.recAct)
open Classical in
noncomputable def mode : (n : ℕ) → Hist Θ A S n → ℕ
  | 0, _ => 0
  | n + 1, h => if mode n (cut n h) ≠ 0 then mode n (cut n h)
      else if SwitchCond σ pen P n (Phi σ pen P n (cut n h)) h.last then n + 2 else 0
lemma Phi_zero (h : Hist Θ A S 0) : Phi σ pen P 0 h = h := rfl
lemma Phi_append (n : ℕ) (h : Hist Θ A S n) (r : Rec Θ A S) :
    Phi σ pen P (n + 1) (h.append r) =
      (Phi σ pen P n h).append (modR (pS σ pen P n (Phi σ pen P n h) (r.post, r.recAct)) r) := by
  simp only [Phi, cut_append, append_last]
lemma mode_zero (h : Hist Θ A S 0) : mode σ pen P 0 h = 0 := rfl
open Classical in
lemma mode_append (n : ℕ) (h : Hist Θ A S n) (r : Rec Θ A S) :
    mode σ pen P (n + 1) (h.append r) =
      if mode σ pen P n h ≠ 0 then mode σ pen P n h
      else if SwitchCond σ pen P n (Phi σ pen P n h) r then n + 2 else 0 := by
  classical
  simp only [mode, cut_append, append_last]
def SameBut (r r' : Rec Θ A S) : Prop :=
  r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ r.2.2.1 = r'.2.2.1 ∧ r.2.2.2.1 = r'.2.2.2.1
lemma sameBut_modR (p : ℝ) (r : Rec Θ A S) : SameBut (modR p r) r :=
  ⟨rfl, rfl, rfl, rfl⟩
lemma Phi_fields (n : ℕ) (h : Hist Θ A S n) (i : Finset.Iic n) :
    SameBut (Phi σ pen P n h i) (h i) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    rw [← append_cut_last h, Phi_append]
    by_cases hi : (i : ℕ) ≤ n
    · rw [append_apply_le _ _ _ hi, append_apply_le _ _ _ hi]
      exact ih _ _
    · rw [append_apply_last _ _ _ hi, append_apply_last _ _ _ hi]
      exact sameBut_modR _ _
lemma deviated_Phi (n : ℕ) (h : Hist Θ A S n) :
    Deviated (Phi σ pen P n h) ↔ Deviated h := by
  unfold Deviated
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨-, h2, h3, -⟩ := Phi_fields σ pen P n h i
    exact ⟨i, by simpa [Rec.recAct, Rec.act, h2, h3] using hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨-, h2, h3, -⟩ := Phi_fields σ pen P n h i
    exact ⟨i, by simpa [Rec.recAct, Rec.act, h2, h3] using hi⟩
lemma priorAt_Phi (n : ℕ) (h : Hist Θ A S n) :
    E.priorAt μ₀ n (Phi σ pen P n h) = E.priorAt μ₀ n h := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [← append_cut_last h, Phi_append, priorAt_append, priorAt_append]
    rfl
lemma measurable_VR (n : ℕ) : Measurable (VR σ pen n) :=
  measurable_recValueAt σ pen RStrategy.obey n
lemma measurable_eta (n : ℕ) : Measurable (eta σ pen P n) :=
  (P.R_meas n).sub (measurable_VR σ pen n)
lemma measurable_Ttil (n : ℕ) : Measurable (Ttil σ pen P n) :=
  ((P.R_meas n).sub (measurable_VR σ pen n)).add (measurable_transferValueAt σ pen n)
lemma measurable_qf (n : ℕ) : Measurable (qf σ pen P n) := by
  unfold qf
  exact Measurable.ite (measurableSet_lt (measurable_eta σ pen P n) measurable_const)
    ((measurable_eta σ pen P n).neg.div (measurable_const.sub (measurable_Ttil σ pen P n)))
    measurable_const
lemma yM_eq (μ : Belief Θ) {X : Type*} [MeasurableSpace X] (f : X → Belief Θ)
    (hf : Measurable f) (x : X) (hx : f x = μ) :
    yM (E := E) μ = ((E.signalKernel.comap f hf) ×ₖ
      Kernel.const X (volume : Measure unitInterval)) x := by
  rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply, hx]; rfl
lemma measurable_etab (n : ℕ) :
    Measurable fun p : Hist Θ A S n × (Belief Θ × A) => etab σ pen P n p.1 p.2 := by
  have hf : Measurable fun p : Hist Θ A S n × (Belief Θ × A) => p.2.1 :=
    measurable_fst.comp measurable_snd
  have : (fun p : Hist Θ A S n × (Belief Θ × A) => etab σ pen P n p.1 p.2) =
      fun p => ∫ y, max (eta σ pen P (n + 1) (p.1.append (p.2.1, p.2.2, p.2.2, y.1, y.2))) 0
        ∂(((E.signalKernel.comap _ hf) ×ₖ Kernel.const _ (volume : Measure unitInterval)) p) := by
    funext p
    unfold etab
    rw [← yM_eq p.2.1 _ hf p rfl]
  rw [this]
  refine (StronglyMeasurable.integral_kernel_prod_right' (f := fun q :
    (Hist Θ A S n × (Belief Θ × A)) × (S × unitInterval) =>
      max (eta σ pen P (n + 1) (q.1.1.append (q.1.2.1, q.1.2.2, q.1.2.2, q.2.1, q.2.2))) 0)
      ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  refine Measurable.max ?_ measurable_const
  refine (measurable_eta σ pen P (n + 1)).comp ?_
  refine (measurable_append (Θ := Θ) (A := A) (S := S) n).comp
    (f := fun q : (Hist Θ A S n × (Belief Θ × A)) × (S × unitInterval) =>
      (q.1.1, ((q.1.2.1, q.1.2.2, q.1.2.2, q.2.1, q.2.2) : Rec Θ A S))) ?_
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  exact (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
lemma measurable_pS (n : ℕ) :
    Measurable fun p : Hist Θ A S n × (Belief Θ × A) => pS σ pen P n p.1 p.2 := by
  unfold pS
  have he := measurable_etab σ pen P n
  have hs : MeasurableSet {p : Hist Θ A S n × (Belief Θ × A) | etab σ pen P n p.1 p.2 = 0} :=
    measurableSet_eq_fun he measurable_const
  refine Measurable.ite hs measurable_const ?_
  exact measurable_const.min ((measurable_const.mul (σ.transfer_measurable n)).div
    (measurable_const.mul he))
lemma measurable_that (n : ℕ) :
    Measurable fun p : Hist Θ A S n × (Belief Θ × A) => that σ pen P n p.1 p.2 := by
  unfold that
  exact (σ.transfer_measurable n).sub (((measurable_const.mul (measurable_pS σ pen P n)).mul
    (measurable_etab σ pen P n)).div measurable_const)
lemma measurable_Phi (n : ℕ) : Measurable (Phi σ pen P n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    have hc := ih.comp (measurable_cut (Θ := Θ) (A := A) (S := S) n (n + 1))
    have hl : Measurable fun h : Hist Θ A S (n + 1) => h.last := measurable_pi_apply _
    refine (measurable_append (Θ := Θ) (A := A) (S := S) n).comp (hc.prodMk ?_)
    refine measurable_modR.comp (((measurable_pS σ pen P n).comp (hc.prodMk ?_)).prodMk hl)
    exact (measurable_fst.comp hl).prodMk (measurable_fst.comp (measurable_snd.comp hl))
lemma measurableSet_switch (n : ℕ) :
    MeasurableSet {p : Hist Θ A S n × Rec Θ A S | SwitchCond σ pen P n p.1 p.2} := by
  have hz : Measurable fun p : Hist Θ A S n × Rec Θ A S => (p.1, (p.2.post, p.2.recAct)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hp := (measurable_pS σ pen P n).comp hz
  refine MeasurableSet.union ?_ ?_
  · refine measurableSet_le (f := fun p : Hist Θ A S n × Rec Θ A S => eta σ pen P (n + 1)
      (p.1.append (modR (pS σ pen P n p.1 (p.2.post, p.2.recAct)) p.2))) ?_ measurable_const
    refine (measurable_eta σ pen P (n + 1)).comp ((measurable_append (Θ := Θ) (A := A) (S := S) n).comp
      (measurable_fst.prodMk (measurable_modR.comp (hp.prodMk measurable_snd))))
  · refine measurableSet_le ?_ hp
    exact measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))
lemma measurable_mode (n : ℕ) : Measurable (mode σ pen P n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    classical
    have hc := ih.comp (measurable_cut (Θ := Θ) (A := A) (S := S) n (n + 1))
    have hl : Measurable fun h : Hist Θ A S (n + 1) => h.last := measurable_pi_apply _
    have hsw : MeasurableSet {h : Hist Θ A S (n + 1) |
        SwitchCond σ pen P n (Phi σ pen P n (cut n h)) h.last} :=
      ((measurable_Phi σ pen P n).comp (measurable_cut n (n + 1))).prodMk hl
        (measurableSet_switch σ pen P n)
    have : mode σ pen P (n + 1) = fun h =>
        (fun q : ℕ × Hist Θ A S (n + 1) => if q.1 ≠ 0 then q.1 else
          if SwitchCond σ pen P n (Phi σ pen P n (cut n q.2)) q.2.last then n + 2 else 0)
          (mode σ pen P n (cut n h), h) := by
      funext h; rfl
    rw [this]
    have hF : Measurable (fun q : ℕ × Hist Θ A S (n + 1) => if q.1 ≠ 0 then q.1 else
          if SwitchCond σ pen P n (Phi σ pen P n (cut n q.2)) q.2.last then n + 2 else 0) := by
      refine measurable_from_prod_countable_right fun k => ?_
      by_cases hk : k ≠ 0
      · simp only [if_pos hk]; exact measurable_const
      · simp only [if_neg hk]
        exact Measurable.ite hsw measurable_const measurable_const
    exact hF.comp (hc.prodMk measurable_id)
lemma etab_nonneg (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A) : 0 ≤ etab σ pen P n g z :=
  integral_nonneg fun _ => le_max_right _ _
lemma pS_nonneg (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A) : 0 ≤ pS σ pen P n g z := by
  unfold pS
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg (mul_nonneg (by linarith [E.δ_lt_one])
      (σ.transfer_nonneg n _)) (mul_nonneg E.δ_pos.le (etab_nonneg σ pen P n g z)))
lemma pS_le_one (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A) : pS σ pen P n g z ≤ 1 := by
  unfold pS
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
lemma pS_mul_le (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A) :
    E.δ * pS σ pen P n g z * etab σ pen P n g z ≤ (1 - E.δ) * σ.transfer n (g, z) := by
  have hδ := E.δ_pos
  by_cases he : etab σ pen P n g z = 0
  · rw [he, mul_zero]
    exact mul_nonneg (by linarith [E.δ_lt_one]) (σ.transfer_nonneg n _)
  · have hpos : 0 < etab σ pen P n g z :=
      lt_of_le_of_ne (etab_nonneg σ pen P n g z) (Ne.symm he)
    have hle : pS σ pen P n g z ≤
        (1 - E.δ) * σ.transfer n (g, z) / (E.δ * etab σ pen P n g z) := by
      unfold pS; rw [if_neg he]; exact min_le_right _ _
    rw [le_div_iff₀ (mul_pos hδ hpos)] at hle
    linarith
lemma that_nonneg (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A) : 0 ≤ that σ pen P n g z := by
  unfold that
  have h1 := pS_mul_le σ pen P n g z
  have h2 : 0 < 1 - E.δ := by linarith [E.δ_lt_one]
  rw [sub_nonneg, div_le_iff₀ h2]
  linarith
lemma that_le (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A) :
    that σ pen P n g z ≤ σ.transfer n (g, z) := by
  unfold that
  have h2 : 0 < 1 - E.δ := by linarith [E.δ_lt_one]
  have : 0 ≤ E.δ * pS σ pen P n g z * etab σ pen P n g z / (1 - E.δ) :=
    div_nonneg (mul_nonneg (mul_nonneg E.δ_pos.le (pS_nonneg σ pen P n g z))
      (etab_nonneg σ pen P n g z)) h2.le
  linarith
lemma pS_eq_one_of_that_pos (n : ℕ) (g : Hist Θ A S n) (z : Belief Θ × A)
    (hpos : 0 < that σ pen P n g z) : pS σ pen P n g z = 1 := by
  by_contra hne
  have he : etab σ pen P n g z ≠ 0 := by
    intro he; apply hne; unfold pS; rw [if_pos he]
  have hep : 0 < etab σ pen P n g z := lt_of_le_of_ne (etab_nonneg σ pen P n g z) (Ne.symm he)
  have hX : pS σ pen P n g z =
      (1 - E.δ) * σ.transfer n (g, z) / (E.δ * etab σ pen P n g z) := by
    have h0 : pS σ pen P n g z =
        min 1 ((1 - E.δ) * σ.transfer n (g, z) / (E.δ * etab σ pen P n g z)) := by
      unfold pS; rw [if_neg he]
    rw [h0] at hne ⊢
    rcases min_choice 1 ((1 - E.δ) * σ.transfer n (g, z) / (E.δ * etab σ pen P n g z)) with
      h | h
    · exact absurd h hne
    · exact h
  have h2 : 0 < 1 - E.δ := by linarith [E.δ_lt_one]
  have : that σ pen P n g z = 0 := by
    unfold that
    rw [hX]
    have hδ := E.δ_pos.ne'
    field_simp
    ring
  linarith
lemma Ttil_eq (n : ℕ) (g : Hist Θ A S n) :
    Ttil σ pen P n g = eta σ pen P n g + transferValueAt σ pen n g := by
  unfold Ttil eta; ring
lemma C_sub_Ttil_pos (n : ℕ) (g : Hist Θ A S n) (hη : eta σ pen P n g < 0) :
    0 < E.C - Ttil σ pen P n g := by
  rw [Ttil_eq]
  have := transferValueAt_le σ pen n g
  linarith
lemma qf_nonneg (n : ℕ) (g : Hist Θ A S n) : 0 ≤ qf σ pen P n g := by
  unfold qf
  split_ifs with h
  · exact div_nonneg (by linarith) (C_sub_Ttil_pos σ pen P n g h).le
  · exact le_rfl
lemma qf_le_one (n : ℕ) (g : Hist Θ A S n) : qf σ pen P n g ≤ 1 := by
  unfold qf
  split_ifs with h
  · have hc := C_sub_Ttil_pos σ pen P n g h
    rw [div_le_one hc, Ttil_eq]
    have := transferValueAt_le σ pen n g
    linarith
  · exact zero_le_one
lemma qf_mul_of_neg (n : ℕ) (g : Hist Θ A S n) (hη : eta σ pen P n g < 0) :
    qf σ pen P n g * (E.C - Ttil σ pen P n g) = - eta σ pen P n g := by
  unfold qf
  rw [if_pos hη]
  have hc := C_sub_Ttil_pos σ pen P n g hη
  field_simp
lemma qf_of_nonneg (n : ℕ) (g : Hist Θ A S n) (hη : 0 ≤ eta σ pen P n g) :
    qf σ pen P n g = 0 := by
  unfold qf; rw [if_neg (not_lt.2 hη)]
end Data
end SQ
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
namespace SQ
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
section Con
variable {E : Env Θ A S} {μ₀ : Belief Θ}
variable (σ : Contract E μ₀) (pen : PenalCode Θ A S) {D : (n : ℕ) → Hist Θ A S n → ℝ}
variable (P : PBData E μ₀ σ pen D)
noncomputable def stageF (n : ℕ) : ℕ → Hist Θ A S n → Measure (Belief Θ × A)
  | 0, h => σ.stage n (Phi σ pen P n h)
  | m + 1, h => P.stg m n (Phi σ pen P m (cut m h), h)
noncomputable def trF (n : ℕ) : ℕ → Hist Θ A S n × (Belief Θ × A) → ℝ
  | 0, p => that σ pen P n (Phi σ pen P n p.1) p.2
  | m + 1, p => P.tr p.2 + qf σ pen P m (Phi σ pen P m (cut m p.1)) * (E.C - P.tr p.2)
lemma measurable_stageF (n k : ℕ) : Measurable (stageF σ pen P n k) := by
  cases k with
  | zero => exact (σ.stage n).measurable.comp (measurable_Phi σ pen P n)
  | succ m =>
    exact (P.stg m n).measurable.comp
      (((measurable_Phi σ pen P m).comp (measurable_cut m n)).prodMk measurable_id)
lemma measurable_trF (n k : ℕ) : Measurable (trF σ pen P n k) := by
  cases k with
  | zero =>
    exact (measurable_that σ pen P n).comp
      (((measurable_Phi σ pen P n).comp measurable_fst).prodMk measurable_snd)
  | succ m =>
    exact (P.tr_meas.comp measurable_snd).add
      (((measurable_qf σ pen P m).comp (((measurable_Phi σ pen P m).comp
        (measurable_cut m n)).comp measurable_fst)).mul
        (measurable_const.sub (P.tr_meas.comp measurable_snd)))
lemma isProb_stageF (n k : ℕ) (h : Hist Θ A S n) :
    IsProbabilityMeasure (stageF σ pen P n k h) := by
  cases k <;> simp only [stageF] <;> infer_instance
lemma bp_stageF (n k : ℕ) (h : Hist Θ A S n) :
    (beliefKernel Θ) ∘ₘ (stageF σ pen P n k h).map Prod.fst = (E.priorAt μ₀ n h : Measure Θ) := by
  cases k with
  | zero =>
    simp only [stageF]
    rw [σ.bayesPlausible n, priorAt_Phi]
  | succ m => exact P.bp m n _ h
lemma trF_nonneg (n k : ℕ) (p : Hist Θ A S n × (Belief Θ × A)) : 0 ≤ trF σ pen P n k p := by
  cases k with
  | zero => exact that_nonneg σ pen P n _ _
  | succ m =>
    simp only [trF]
    have := P.tr_le p.2
    exact add_nonneg (P.tr_nonneg _) (mul_nonneg (qf_nonneg σ pen P m _) (by linarith))
lemma trF_le (n k : ℕ) (p : Hist Θ A S n × (Belief Θ × A)) : trF σ pen P n k p ≤ E.C := by
  cases k with
  | zero => exact (that_le σ pen P n _ _).trans (σ.transfer_le n _)
  | succ m =>
    simp only [trF]
    have h1 := P.tr_le p.2
    have h2 := qf_le_one σ pen P m (Phi σ pen P m (cut m p.1))
    have h3 := qf_nonneg σ pen P m (Phi σ pen P m (cut m p.1))
    nlinarith
noncomputable def sq : Contract E μ₀ where
  stage n :=
    { toFun := fun h => stageF σ pen P n (mode σ pen P n h) h
      measurable' := by
        have hF : Measurable (fun q : ℕ × Hist Θ A S n => stageF σ pen P n q.1 q.2) :=
          measurable_from_prod_countable_right fun k => measurable_stageF σ pen P n k
        exact hF.comp ((measurable_mode σ pen P n).prodMk measurable_id) }
  stage_markov n := ⟨fun h => isProb_stageF σ pen P n _ h⟩
  bayesPlausible n h := bp_stageF σ pen P n _ h
  transfer n p := trF σ pen P n (mode σ pen P n p.1) p
  transfer_measurable n := by
    have hF : Measurable (fun q : ℕ × (Hist Θ A S n × (Belief Θ × A)) => trF σ pen P n q.1 q.2) :=
      measurable_from_prod_countable_right fun k => measurable_trF σ pen P n k
    exact hF.comp (((measurable_mode σ pen P n).comp measurable_fst).prodMk measurable_id)
  transfer_nonneg n p := trF_nonneg σ pen P n _ p
  transfer_le n p := trF_le σ pen P n _ p
lemma sq_stage (n : ℕ) (h : Hist Θ A S n) :
    (sq σ pen P).stage n h = stageF σ pen P n (mode σ pen P n h) h := rfl
lemma sq_transfer (n : ℕ) (h : Hist Θ A S n) (z : Belief Θ × A) :
    (sq σ pen P).transfer n (h, z) = trF σ pen P n (mode σ pen P n h) (h, z) := rfl
lemma sq_stage_sigma (n : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = 0) :
    (sq σ pen P).stage n h = σ.stage n (Phi σ pen P n h) := by
  rw [sq_stage, hm]; rfl
lemma sq_transfer_sigma (n : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = 0)
    (z : Belief Θ × A) :
    (sq σ pen P).transfer n (h, z) = that σ pen P n (Phi σ pen P n h) z := by
  rw [sq_transfer, hm]; rfl
lemma sq_stage_pb (n m : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = m + 1) :
    (sq σ pen P).stage n h = P.stg m n (Phi σ pen P m (cut m h), h) := by
  rw [sq_stage, hm]; rfl
lemma sq_transfer_pb (n m : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = m + 1)
    (z : Belief Θ × A) :
    (sq σ pen P).transfer n (h, z) =
      P.tr z + qf σ pen P m (Phi σ pen P m (cut m h)) * (E.C - P.tr z) := by
  rw [sq_transfer, hm]; rfl
lemma mode_anchor (n m : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = m + 1) :
    m ≤ n ∧ mode σ pen P m (cut m h) = m + 1 := by
  induction n with
  | zero => simp [mode] at hm
  | succ n ih =>
    rw [← append_cut_last h, mode_append] at hm
    by_cases h0 : mode σ pen P n (cut n h) ≠ 0
    · rw [if_pos h0] at hm
      obtain ⟨h1, h2⟩ := ih (cut n h) hm
      refine ⟨by omega, ?_⟩
      rwa [cut_cut h1] at h2
    · rw [if_neg h0] at hm
      split_ifs at hm with hs
      · have : m = n + 1 := by omega
        subst this
        refine ⟨le_rfl, ?_⟩
        rw [cut_self, ← append_cut_last h, mode_append, if_neg h0, if_pos hs]
lemma mode_persist (m : ℕ) (j : ℕ) (hs : Hist Θ A S (m + j))
    (hm : mode σ pen P m (cut m hs) ≠ 0) :
    mode σ pen P (m + j) hs = mode σ pen P m (cut m hs) := by
  induction j with
  | zero => show mode σ pen P m hs = mode σ pen P m (cut m hs); rw [cut_self]
  | succ j ih =>
    have e : m + (j + 1) = (m + j) + 1 := by omega
    have key : ∀ (hs : Hist Θ A S ((m + j) + 1)), mode σ pen P m (cut m hs) ≠ 0 →
        mode σ pen P ((m + j) + 1) hs = mode σ pen P m (cut m hs) := by
      intro hs hm
      conv_lhs => rw [← append_cut_last hs]
      rw [mode_append]
      have hc : cut m hs = cut m (cut (m + j) hs) := (cut_cut (by omega) hs).symm
      rw [hc] at hm ⊢
      rw [ih _ hm, if_pos hm]
    exact key hs hm
lemma mode_extends {m s : ℕ} {hs : Hist Θ A S s} {h : Hist Θ A S m} (he : Extends hs h)
    (hm : mode σ pen P m h ≠ 0) : mode σ pen P s hs = mode σ pen P m h := by
  obtain ⟨hle, rfl⟩ := he
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [← cut_eq_frestrictLe₂] at hm ⊢
  exact mode_persist σ pen P m j hs hm
lemma mode_succ_of_ne (n : ℕ) (h : Hist Θ A S n) (r : Rec Θ A S)
    (hm : mode σ pen P n h ≠ 0) : mode σ pen P (n + 1) (h.append r) = mode σ pen P n h := by
  rw [mode_append, if_pos hm]
lemma mode_succ_switch (n : ℕ) (h : Hist Θ A S n) (r : Rec Θ A S)
    (hm : mode σ pen P n h = 0) (hs : SwitchCond σ pen P n (Phi σ pen P n h) r) :
    mode σ pen P (n + 1) (h.append r) = n + 2 := by
  rw [mode_append, if_neg (by omega), if_pos hs]
lemma mode_succ_noswitch (n : ℕ) (h : Hist Θ A S n) (r : Rec Θ A S)
    (hm : mode σ pen P n h = 0) (hs : ¬ SwitchCond σ pen P n (Phi σ pen P n h) r) :
    mode σ pen P (n + 1) (h.append r) = 0 := by
  rw [mode_append, if_neg (by omega), if_neg hs]
lemma follows_pb (m : ℕ) (h : Hist Θ A S m) (hm : mode σ pen P m h = m + 1) :
    FollowsPB (sq σ pen P) P.stg P.tr m (Phi σ pen P m h) h
      (qf σ pen P m (Phi σ pen P m h)) := by
  intro s hs he hd
  have hms : mode σ pen P s hs = m + 1 := by
    rw [mode_extends σ pen P he (by omega), hm]
  have hc := cut_extends he
  refine ⟨?_, fun z => ?_⟩
  · rw [sq_stage_pb σ pen P s m hs hms, hc]
  · rw [sq_transfer_pb σ pen P s m hs hms, hc]
end Con
end SQ
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
namespace SQ
lemma abs_integral_le_prob {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x)
  simpa [Real.norm_eq_abs] using this
lemma integrable_of_bdd {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x)
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
lemma measurable_app_y {n : ℕ} (h : Hist Θ A S n) (μ : Belief Θ) (a b : A) :
    Measurable (fun y : S × unitInterval => h.append ((μ, a, b, y.1, y.2) : Rec Θ A S)) :=
  (measurable_append (Θ := Θ) (A := A) (S := S) n).comp
    (f := fun y : S × unitInterval => (h, ((μ, a, b, y.1, y.2) : Rec Θ A S))) (by fun_prop)
section Val
variable {E : Env Θ A S} {μ₀ : Belief Θ}
variable (σ : Contract E μ₀) (pen : PenalCode Θ A S) {D : (n : ℕ) → Hist Θ A S n → ℝ}
variable (P : PBData E μ₀ σ pen D)
instance instProbYM_SQ (μ : Belief Θ) : IsProbabilityMeasure (yM (E := E) μ) := by
  unfold yM; infer_instance
noncomputable def pbConst (m : ℕ) (g : Hist Θ A S m) : Contract E μ₀ where
  stage s := (P.stg m s).comap (fun hs => (g, hs)) (measurable_const.prodMk measurable_id)
  stage_markov s := by infer_instance
  bayesPlausible s hs := by rw [Kernel.comap_apply]; exact P.bp m s g hs
  transfer s q := P.tr q.2
  transfer_measurable s := P.tr_meas.comp measurable_snd
  transfer_nonneg s q := P.tr_nonneg _
  transfer_le s q := P.tr_le _
lemma abs_R_le (m : ℕ) (g : Hist Θ A S m) (hg : ¬ Deviated g) :
    |P.R m g| ≤ supNorm E.u + E.C := by
  have hf : FollowsPB (pbConst σ pen P m g) P.stg P.tr m g g 0 := by
    intro s hs _ _
    refine ⟨?_, fun z => ?_⟩
    · exact Kernel.comap_apply (P.stg m s) (measurable_const.prodMk measurable_id) hs
    · show P.tr z = _; ring
  have := (P.val (pbConst σ pen P m g) m g g 0 le_rfl zero_le_one hg hg rfl hf).1
  rw [zero_mul, add_zero] at this
  rw [← this]
  exact abs_recValueAt_le _ _ _ _ _
lemma abs_eta_le (m : ℕ) (g : Hist Θ A S m) (hg : ¬ Deviated g) :
    |eta σ pen P m g| ≤ 2 * (supNorm E.u + E.C) := by
  unfold eta VR
  have h1 := abs_R_le σ pen P m g hg
  have h2 := abs_recValueAt_le σ pen RStrategy.obey m g
  rw [abs_le] at *
  constructor <;> linarith
lemma pb_values (m : ℕ) (h : Hist Θ A S m) (hm : mode σ pen P m h = m + 1)
    (hd : ¬ Deviated h) :
    recValueAt (sq σ pen P) pen RStrategy.obey m h =
        VR σ pen m (Phi σ pen P m h) + max (eta σ pen P m (Phi σ pen P m h)) 0 ∧
      senValueAt (sq σ pen P) pen m h =
        senValueAt σ pen m (Phi σ pen P m h) -
          E.k * max (eta σ pen P m (Phi σ pen P m h)) 0 := by
  set g := Phi σ pen P m h with hgdef
  have hg : ¬ Deviated g := (deviated_Phi σ pen P m h).not.2 hd
  obtain ⟨h1, h2⟩ := P.val (sq σ pen P) m g h (qf σ pen P m g) (qf_nonneg σ pen P m g)
    (qf_le_one σ pen P m g) hg hd (priorAt_Phi σ pen P m h).symm (follows_pb σ pen P m h hm)
  have hT : P.R m g - recValueAt σ pen RStrategy.obey m g + transferValueAt σ pen m g =
      Ttil σ pen P m g := rfl
  rw [hT] at h1 h2
  by_cases hη : eta σ pen P m g < 0
  · have hq := qf_mul_of_neg σ pen P m g hη
    rw [max_eq_right hη.le]
    constructor
    · rw [h1, hq]; unfold eta VR; ring
    · rw [h2, mul_assoc E.k, hq]; unfold eta VR; ring
  · push Not at hη
    have hq := qf_of_nonneg σ pen P m g hη
    rw [max_eq_left hη]
    constructor
    · rw [h1, hq]; unfold eta VR; ring
    · rw [h2, hq]; unfold eta VR; ring
lemma step_core (n : ℕ) (h : Hist Θ A S n) (z : Belief Θ × A)
    (W' W : Hist Θ A S (n + 1) → ℝ) (hW' : Measurable W') (hW : Measurable W)
    (B : ℝ) (hB' : ∀ x, |W' x| ≤ B) (hB : ∀ x, |W x| ≤ B) (κ ε : ℝ) (hε : 0 ≤ ε)
    (hg : ¬ Deviated (Phi σ pen P n h))
    (hsw : ∀ y : S × unitInterval,
      SwitchCond σ pen P n (Phi σ pen P n h) (z.1, z.2, z.2, y.1, y.2) →
      W' (h.append (z.1, z.2, z.2, y.1, y.2)) =
        W ((Phi σ pen P n h).append (z.1, z.2, z.2, y.1,
          splitDraw (pS σ pen P n (Phi σ pen P n h) z) y.2)) +
        κ * max (eta σ pen P (n + 1) ((Phi σ pen P n h).append (z.1, z.2, z.2, y.1,
          splitDraw (pS σ pen P n (Phi σ pen P n h) z) y.2))) 0)
    (hns : ∀ y : S × unitInterval,
      ¬ SwitchCond σ pen P n (Phi σ pen P n h) (z.1, z.2, z.2, y.1, y.2) →
      |W' (h.append (z.1, z.2, z.2, y.1, y.2)) -
        W ((Phi σ pen P n h).append (z.1, z.2, z.2, y.1,
          splitDraw (pS σ pen P n (Phi σ pen P n h) z) y.2))| ≤ ε) :
    |∫ y, W' (h.append (z.1, z.2, z.2, y.1, y.2)) ∂(yM (E := E) z.1) -
        ∫ y, W ((Phi σ pen P n h).append (z.1, z.2, z.2, y.1, y.2)) ∂(yM (E := E) z.1) -
        κ * (pS σ pen P n (Phi σ pen P n h) z * etab σ pen P n (Phi σ pen P n h) z)| ≤ ε := by
  set g := Phi σ pen P n h with hgdef
  set p := pS σ pen P n g z with hpdef
  have hp0 : 0 ≤ p := pS_nonneg σ pen P n g z
  have hp1 : p ≤ 1 := pS_le_one σ pen P n g z
  set G : S × unitInterval → ℝ := fun y => W (g.append (z.1, z.2, z.2, y.1, y.2)) with hGdef
  set H : S × unitInterval → ℝ :=
    fun y => max (eta σ pen P (n + 1) (g.append (z.1, z.2, z.2, y.1, y.2))) 0 with hHdef
  have hGm : Measurable G := hW.comp (measurable_app_y g z.1 z.2 z.2)
  have hHm : Measurable H :=
    ((measurable_eta σ pen P (n + 1)).comp (measurable_app_y g z.1 z.2 z.2)).max measurable_const
  have hsplit := measurable_splitDraw' p
  set a : S × unitInterval → ℝ := fun y => W' (h.append (z.1, z.2, z.2, y.1, y.2)) with hadef
  set b : S × unitInterval → ℝ := fun y => G (y.1, splitDraw p y.2) with hbdef
  set c : S × unitInterval → ℝ :=
    fun y => if ((y.2 : unitInterval) : ℝ) ≤ p then H (y.1, splitDraw p y.2) else 0 with hcdef
  have ham : Measurable a := hW'.comp (measurable_app_y h z.1 z.2 z.2)
  have hbm : Measurable b := hGm.comp (measurable_fst.prodMk (hsplit.comp measurable_snd))
  have hcm : Measurable c :=
    Measurable.ite (measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const)
      (hHm.comp (measurable_fst.prodMk (hsplit.comp measurable_snd))) measurable_const
  have hb_int : ∫ y, G y ∂(yM (E := E) z.1) = ∫ y, b y ∂(yM (E := E) z.1) :=
    (integral_split (E.signalKernel z.1) p hp0 hp1 G hGm).symm
  have hc_int : ∫ y, c y ∂(yM (E := E) z.1) = p * etab σ pen P n g z :=
    integral_split_low (E.signalKernel z.1) p hp0 hp1 H hHm
  have hia : Integrable a (yM (E := E) z.1) := integrable_of_bdd _ a ham B fun y => hB' _
  have hib : Integrable b (yM (E := E) z.1) := integrable_of_bdd _ b hbm B fun y => hB _
  have hHb : ∀ y, |H y| ≤ 2 * (supNorm E.u + E.C) := by
    intro y
    have hd : ¬ Deviated (g.append (z.1, z.2, z.2, y.1, y.2)) := by
      rw [deviated_append]; push Not; exact ⟨hg, rfl⟩
    have := abs_eta_le σ pen P (n + 1) _ hd
    rw [abs_of_nonneg (le_max_right _ _)]
    have h0 : 0 ≤ supNorm E.u + E.C := by
      have := two_supNorm_le_C E; have := supNorm_nonneg' E.u; linarith
    exact max_le ((le_abs_self _).trans this) (by linarith)
  have hcb : ∀ y, |c y| ≤ 2 * (supNorm E.u + E.C) := by
    intro y
    simp only [hcdef]
    split_ifs
    · exact hHb _
    · simp; have := two_supNorm_le_C E; have := supNorm_nonneg' E.u; linarith
  have hic : Integrable c (yM (E := E) z.1) := integrable_of_bdd _ c hcm _ hcb
  have hpt : ∀ y, |a y - b y - κ * c y| ≤ ε := by
    intro y
    by_cases hs : SwitchCond σ pen P n g (z.1, z.2, z.2, y.1, y.2)
    · have e1 := hsw y hs
      have ec : c y = max (eta σ pen P (n + 1) (g.append (z.1, z.2, z.2, y.1,
          splitDraw p y.2))) 0 := by
        simp only [hcdef, hHdef]
        split_ifs with hy
        · rfl
        · rcases hs with hs | hs
          · exact (max_eq_right hs).symm
          · exact absurd hs hy
      simp only [hadef, hbdef, hGdef]
      rw [ec, e1]
      simp [hε]
    · have e1 := hns y hs
      have ec : c y = 0 := by
        simp only [hcdef]
        rw [if_neg]
        intro hy; exact hs (Or.inr hy)
      simp only [hadef, hbdef, hGdef] at e1 ⊢
      rw [ec, mul_zero, sub_zero]; exact e1
  have key : ∫ y, a y ∂(yM (E := E) z.1) - ∫ y, b y ∂(yM (E := E) z.1) -
      κ * ∫ y, c y ∂(yM (E := E) z.1) = ∫ y, (a y - b y - κ * c y) ∂(yM (E := E) z.1) := by
    have h1 : ∫ y, (a y - b y - κ * c y) ∂(yM (E := E) z.1) =
        ∫ y, (a y - b y) ∂(yM (E := E) z.1) - ∫ y, κ * c y ∂(yM (E := E) z.1) :=
      integral_sub (hia.sub hib) (hic.const_mul κ)
    have h2 : ∫ y, (a y - b y) ∂(yM (E := E) z.1) =
        ∫ y, a y ∂(yM (E := E) z.1) - ∫ y, b y ∂(yM (E := E) z.1) := integral_sub hia hib
    rw [h1, h2, integral_const_mul]
  have := abs_integral_le_prob (yM (E := E) z.1) (fun y => a y - b y - κ * c y) ε hpt
  rw [← key, hc_int, ← hb_int] at this
  exact this
lemma B_nonneg : 0 ≤ supNorm E.u + E.C := by
  have := two_supNorm_le_C E; have := supNorm_nonneg' E.u; linarith
lemma BS_nonneg : 0 ≤ supNorm E.v + E.k * E.C :=
  add_nonneg (supNorm_nonneg' E.v) (mul_nonneg E.k_pos.le (C_nonneg E))
lemma abs_obeyValue_le (c : Contract E μ₀) (n : ℕ) (h : Hist Θ A S n) (μ : Belief Θ) (a : A) :
    |obeyValue c pen n h μ a| ≤ supNorm E.u + E.C := by
  unfold obeyValue
  have hδ0 := E.δ_pos; have hδ1 := E.δ_lt_one
  have h1 := abs_expU_le E μ a
  have h2 := c.transfer_nonneg n (h, μ, a); have h3 := c.transfer_le n (h, μ, a)
  have h4 : |∫ z, recValueAt c pen RStrategy.obey (n + 1) (h.append (μ, a, a, z.1, z.2))
      ∂((E.signalKernel μ).prod (volume : Measure unitInterval))| ≤ supNorm E.u + E.C :=
    abs_integral_le_prob _ _ _ fun _ => abs_recValueAt_le _ _ _ _ _
  rw [abs_le] at h1 h4 ⊢
  constructor <;> nlinarith
lemma abs_senObey_le (c : Contract E μ₀) (n : ℕ) (h : Hist Θ A S n) (μ : Belief Θ) (a : A) :
    |senObey c pen n h μ a| ≤ supNorm E.v + E.k * E.C := by
  unfold senObey
  have hδ0 := E.δ_pos; have hδ1 := E.δ_lt_one; have hk := E.k_pos
  have h1 := abs_expV_le E μ a
  have h2 := c.transfer_nonneg n (h, μ, a); have h3 := c.transfer_le n (h, μ, a)
  have h4 : |∫ z, senValueAt c pen (n + 1) (h.append (μ, a, a, z.1, z.2))
      ∂((E.signalKernel μ).prod (volume : Measure unitInterval))| ≤ supNorm E.v + E.k * E.C :=
    abs_integral_le_prob _ _ _ fun _ => abs_senValueAt_le _ _ _ _
  have h5 : E.k * c.transfer n (h, μ, a) ≤ E.k * E.C := mul_le_mul_of_nonneg_left h3 hk.le
  have h6 : 0 ≤ E.k * c.transfer n (h, μ, a) := mul_nonneg hk.le h2
  rw [abs_le] at h1 h4 ⊢
  constructor <;> nlinarith
lemma Phi_succ_obey (n : ℕ) (h : Hist Θ A S n) (z : Belief Θ × A) (y : S × unitInterval) :
    Phi σ pen P (n + 1) (h.append (z.1, z.2, z.2, y.1, y.2)) =
      (Phi σ pen P n h).append (z.1, z.2, z.2, y.1,
        splitDraw (pS σ pen P n (Phi σ pen P n h) z) y.2) := by
  rw [Phi_append]; rfl
lemma notDev_succ_obey (n : ℕ) (h : Hist Θ A S n) (hd : ¬ Deviated h) (z : Belief Θ × A)
    (y : S × unitInterval) : ¬ Deviated (h.append ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S)) := by
  rw [deviated_append]; push Not; exact ⟨hd, rfl⟩
lemma obey_diff (n : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = 0) (hd : ¬ Deviated h)
    (ε : ℝ) (hε : 0 ≤ ε)
    (IH : ∀ h' : Hist Θ A S (n + 1), mode σ pen P (n + 1) h' = 0 → ¬ Deviated h' →
      |recValueAt (sq σ pen P) pen RStrategy.obey (n + 1) h' -
        VR σ pen (n + 1) (Phi σ pen P (n + 1) h')| ≤ ε)
    (z : Belief Θ × A) :
    |obeyValue (sq σ pen P) pen n h z.1 z.2 -
      obeyValue σ pen n (Phi σ pen P n h) z.1 z.2| ≤ E.δ * ε := by
  have hg : ¬ Deviated (Phi σ pen P n h) := (deviated_Phi σ pen P n h).not.2 hd
  have core := step_core σ pen P n h z (recValueAt (sq σ pen P) pen RStrategy.obey (n + 1))
    (recValueAt σ pen RStrategy.obey (n + 1)) (measurable_recValueAt _ _ _ _)
    (measurable_recValueAt _ _ _ _) (supNorm E.u + E.C) (fun _ => abs_recValueAt_le _ _ _ _ _)
    (fun _ => abs_recValueAt_le _ _ _ _ _) 1 ε hε hg
    (fun y hs => by
      have hm' := mode_succ_switch σ pen P n h _ hm hs
      obtain ⟨e1, -⟩ := pb_values σ pen P (n + 1) _ hm' (notDev_succ_obey n h hd z y)
      rw [e1, Phi_succ_obey]; unfold VR; ring)
    (fun y hs => by
      have hm' := mode_succ_noswitch σ pen P n h _ hm hs
      have := IH _ hm' (notDev_succ_obey n h hd z y)
      rwa [Phi_succ_obey] at this)
  have ht := sq_transfer_sigma σ pen P n h hm z
  have hδ1 : 1 - E.δ ≠ 0 := by linarith [E.δ_lt_one]
  have key : obeyValue (sq σ pen P) pen n h z.1 z.2 -
      obeyValue σ pen n (Phi σ pen P n h) z.1 z.2 =
      E.δ * (∫ y, recValueAt (sq σ pen P) pen RStrategy.obey (n + 1)
          (h.append (z.1, z.2, z.2, y.1, y.2)) ∂(yM (E := E) z.1) -
        ∫ y, recValueAt σ pen RStrategy.obey (n + 1)
          ((Phi σ pen P n h).append (z.1, z.2, z.2, y.1, y.2)) ∂(yM (E := E) z.1) -
        1 * (pS σ pen P n (Phi σ pen P n h) z * etab σ pen P n (Phi σ pen P n h) z)) := by
    unfold obeyValue yM
    rw [show ((z.1, z.2) : Belief Θ × A) = z from rfl, ht]
    unfold that
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos E.δ_pos]
  exact mul_le_mul_of_nonneg_left core E.δ_pos.le
lemma sen_diff (n : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = 0) (hd : ¬ Deviated h)
    (ε : ℝ) (hε : 0 ≤ ε)
    (IH : ∀ h' : Hist Θ A S (n + 1), mode σ pen P (n + 1) h' = 0 → ¬ Deviated h' →
      |senValueAt (sq σ pen P) pen (n + 1) h' -
        senValueAt σ pen (n + 1) (Phi σ pen P (n + 1) h')| ≤ ε)
    (z : Belief Θ × A) :
    |senObey (sq σ pen P) pen n h z.1 z.2 -
      senObey σ pen n (Phi σ pen P n h) z.1 z.2| ≤ E.δ * ε := by
  have hg : ¬ Deviated (Phi σ pen P n h) := (deviated_Phi σ pen P n h).not.2 hd
  have core := step_core σ pen P n h z (senValueAt (sq σ pen P) pen (n + 1))
    (senValueAt σ pen (n + 1)) (measurable_senValueAt _ _ _)
    (measurable_senValueAt _ _ _) (supNorm E.v + E.k * E.C) (fun _ => abs_senValueAt_le _ _ _ _)
    (fun _ => abs_senValueAt_le _ _ _ _) (-E.k) ε hε hg
    (fun y hs => by
      have hm' := mode_succ_switch σ pen P n h _ hm hs
      obtain ⟨-, e1⟩ := pb_values σ pen P (n + 1) _ hm' (notDev_succ_obey n h hd z y)
      rw [e1, Phi_succ_obey]; ring)
    (fun y hs => by
      have hm' := mode_succ_noswitch σ pen P n h _ hm hs
      have := IH _ hm' (notDev_succ_obey n h hd z y)
      rwa [Phi_succ_obey] at this)
  have ht := sq_transfer_sigma σ pen P n h hm z
  have hδ1 : 1 - E.δ ≠ 0 := by linarith [E.δ_lt_one]
  have key : senObey (sq σ pen P) pen n h z.1 z.2 -
      senObey σ pen n (Phi σ pen P n h) z.1 z.2 =
      E.δ * (∫ y, senValueAt (sq σ pen P) pen (n + 1)
          (h.append (z.1, z.2, z.2, y.1, y.2)) ∂(yM (E := E) z.1) -
        ∫ y, senValueAt σ pen (n + 1)
          ((Phi σ pen P n h).append (z.1, z.2, z.2, y.1, y.2)) ∂(yM (E := E) z.1) -
        (-E.k) * (pS σ pen P n (Phi σ pen P n h) z * etab σ pen P n (Phi σ pen P n h) z)) := by
    unfold senObey yM
    rw [show ((z.1, z.2) : Belief Θ × A) = z from rfl, ht]
    unfold that
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos E.δ_pos]
  exact mul_le_mul_of_nonneg_left core E.δ_pos.le
lemma contraction_R (k : ℕ) : ∀ n (h : Hist Θ A S n), mode σ pen P n h = 0 → ¬ Deviated h →
    |recValueAt (sq σ pen P) pen RStrategy.obey n h - VR σ pen n (Phi σ pen P n h)| ≤
      E.δ ^ k * (2 * (supNorm E.u + E.C)) := by
  induction k with
  | zero =>
    intro n h _ _
    have h1 := abs_recValueAt_le (sq σ pen P) pen RStrategy.obey n h
    have h2 := abs_recValueAt_le σ pen RStrategy.obey n (Phi σ pen P n h)
    unfold VR
    rw [pow_zero, one_mul]
    calc _ ≤ |recValueAt (sq σ pen P) pen RStrategy.obey n h| +
          |recValueAt σ pen RStrategy.obey n (Phi σ pen P n h)| := abs_sub _ _
      _ ≤ _ := by linarith
  | succ k ih =>
    intro n h hm hd
    have hg : ¬ Deviated (Phi σ pen P n h) := (deviated_Phi σ pen P n h).not.2 hd
    have hε : 0 ≤ E.δ ^ k * (2 * (supNorm E.u + E.C)) :=
      mul_nonneg (pow_nonneg E.δ_pos.le _) (by linarith [B_nonneg (E := E)])
    have hdiff := obey_diff σ pen P n h hm hd _ hε (ih (n + 1))
    unfold VR
    rw [recValueAt_obey_eq _ pen n h hd, recValueAt_obey_eq σ pen n _ hg,
      sq_stage_sigma σ pen P n h hm]
    have hi1 : Integrable (fun z : Belief Θ × A => obeyValue (sq σ pen P) pen n h z.1 z.2)
        (σ.stage n (Phi σ pen P n h)) :=
      integrable_of_bdd _ _ ((measurable_obeyValue _ pen n).comp
        (measurable_const.prodMk measurable_id)) _ fun z => abs_obeyValue_le pen _ n h z.1 z.2
    have hi2 : Integrable (fun z : Belief Θ × A => obeyValue σ pen n (Phi σ pen P n h) z.1 z.2)
        (σ.stage n (Phi σ pen P n h)) :=
      integrable_of_bdd _ _ ((measurable_obeyValue _ pen n).comp
        (measurable_const.prodMk measurable_id)) _ fun z => abs_obeyValue_le pen _ n _ z.1 z.2
    rw [← integral_sub hi1 hi2, pow_succ, mul_comm (E.δ ^ k) E.δ, mul_assoc]
    exact abs_integral_le_prob _ _ _ hdiff
lemma contraction_S (k : ℕ) : ∀ n (h : Hist Θ A S n), mode σ pen P n h = 0 → ¬ Deviated h →
    |senValueAt (sq σ pen P) pen n h - senValueAt σ pen n (Phi σ pen P n h)| ≤
      E.δ ^ k * (2 * (supNorm E.v + E.k * E.C)) := by
  induction k with
  | zero =>
    intro n h _ _
    have h1 := abs_senValueAt_le (sq σ pen P) pen n h
    have h2 := abs_senValueAt_le σ pen n (Phi σ pen P n h)
    rw [pow_zero, one_mul]
    calc _ ≤ |senValueAt (sq σ pen P) pen n h| +
          |senValueAt σ pen n (Phi σ pen P n h)| := abs_sub _ _
      _ ≤ _ := by linarith
  | succ k ih =>
    intro n h hm hd
    have hg : ¬ Deviated (Phi σ pen P n h) := (deviated_Phi σ pen P n h).not.2 hd
    have hε : 0 ≤ E.δ ^ k * (2 * (supNorm E.v + E.k * E.C)) :=
      mul_nonneg (pow_nonneg E.δ_pos.le _) (by linarith [BS_nonneg (E := E)])
    have hdiff := sen_diff σ pen P n h hm hd _ hε (ih (n + 1))
    rw [senValueAt_eq _ pen n h hd, senValueAt_eq σ pen n _ hg,
      sq_stage_sigma σ pen P n h hm]
    have hi1 : Integrable (fun z : Belief Θ × A => senObey (sq σ pen P) pen n h z.1 z.2)
        (σ.stage n (Phi σ pen P n h)) :=
      integrable_of_bdd _ _ ((measurable_senObey _ pen n).comp
        (measurable_const.prodMk measurable_id)) _ fun z => abs_senObey_le pen _ n h z.1 z.2
    have hi2 : Integrable (fun z : Belief Θ × A => senObey σ pen n (Phi σ pen P n h) z.1 z.2)
        (σ.stage n (Phi σ pen P n h)) :=
      integrable_of_bdd _ _ ((measurable_senObey _ pen n).comp
        (measurable_const.prodMk measurable_id)) _ fun z => abs_senObey_le pen _ n _ z.1 z.2
    rw [← integral_sub hi1 hi2, pow_succ, mul_comm (E.δ ^ k) E.δ, mul_assoc]
    exact abs_integral_le_prob _ _ _ hdiff
lemma eq_of_pow_bound (x c : ℝ) (h : ∀ k : ℕ, |x| ≤ E.δ ^ k * c) : x = 0 := by
  have ht : Tendsto (fun k : ℕ => E.δ ^ k * c) atTop (𝓝 (0 * c)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one E.δ_pos.le E.δ_lt_one).mul_const c
  rw [zero_mul] at ht
  have : |x| ≤ 0 := ge_of_tendsto' ht h
  exact abs_nonpos_iff.1 this
lemma VR_eq (n : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = 0) (hd : ¬ Deviated h) :
    recValueAt (sq σ pen P) pen RStrategy.obey n h = VR σ pen n (Phi σ pen P n h) :=
  sub_eq_zero.1 (eq_of_pow_bound (E := E) _ _ fun k => contraction_R σ pen P k n h hm hd)
lemma VS_eq (n : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = 0) (hd : ¬ Deviated h) :
    senValueAt (sq σ pen P) pen n h = senValueAt σ pen n (Phi σ pen P n h) :=
  sub_eq_zero.1 (eq_of_pow_bound (E := E) _ _ fun k => contraction_S σ pen P k n h hm hd)
lemma obey_eq (n : ℕ) (h : Hist Θ A S n) (hm : mode σ pen P n h = 0) (hd : ¬ Deviated h)
    (z : Belief Θ × A) :
    obeyValue (sq σ pen P) pen n h z.1 z.2 = obeyValue σ pen n (Phi σ pen P n h) z.1 z.2 := by
  have := obey_diff σ pen P n h hm hd 0 le_rfl (fun h' hm' hd' => by
    rw [VR_eq σ pen P (n + 1) h' hm' hd', sub_self, abs_zero]) z
  rw [mul_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
end Val
end SQ
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
namespace SQ
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
section AC
variable {E : Env Θ A S} {μ₀ : Belief Θ}
noncomputable def recLaw (E : Env Θ A S) (z : Belief Θ × A) : Measure (Rec Θ A S) :=
  ((E.signalKernel z.1).prod (volume : Measure unitInterval)).map
    (fun y => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S))
lemma measurable_rec_z : Measurable (fun q : (Belief Θ × A) × (S × unitInterval) =>
    ((q.1.1, q.1.2, q.1.2, q.2.1, q.2.2) : Rec Θ A S)) := by fun_prop
lemma recLaw_apply (z : Belief Θ × A) (s : Set (Rec Θ A S)) (hs : MeasurableSet s) :
    recLaw E z s = yM (E := E) z.1 {y | ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S) ∈ s} := by
  unfold recLaw yM
  rw [Measure.map_apply (f := fun y : S × unitInterval => ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S))
    (by fun_prop) hs]
  rfl
lemma measurable_recLaw : Measurable (recLaw (S := S) E) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hf : Measurable fun z : Belief Θ × A => z.1 := measurable_fst
  have hT : MeasurableSet {q : (Belief Θ × A) × (S × unitInterval) |
      ((q.1.1, q.1.2, q.1.2, q.2.1, q.2.2) : Rec Θ A S) ∈ s} := measurable_rec_z hs
  have := Kernel.measurable_kernel_prodMk_left
    (κ := (E.signalKernel.comap _ hf) ×ₖ Kernel.const _ (volume : Measure unitInterval)) hT
  convert this using 1
  funext z
  rw [recLaw_apply z s hs, yM_eq z.1 _ hf z rfl]
  rfl
lemma stepKernel_obey' (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ) (h : Hist Θ A S n)
    (hd : ¬ Deviated h) :
    stepKernel c pen RStrategy.obey n h = (c.stage n h).bind (recLaw E) :=
  stepKernel_obey c pen n h hd
variable (σ : Contract E μ₀) (pen : PenalCode Θ A S) {D : (n : ℕ) → Hist Θ A S n → ℝ}
variable (P : PBData E μ₀ σ pen D)
def Mset (n : ℕ) : Set (Hist Θ A S n) := {h | mode σ pen P n h = 0 ∧ ¬ Deviated h}
lemma measurableSet_Mset (n : ℕ) : MeasurableSet (Mset σ pen P n) :=
  ((measurable_mode σ pen P n) (measurableSet_singleton 0)).inter
    (measurableSet_deviated n).compl
lemma mem_Mset_of_succ (n : ℕ) (h : Hist Θ A S n) (r : Rec Θ A S)
    (hr : h.append r ∈ Mset σ pen P (n + 1)) : h ∈ Mset σ pen P n := by
  obtain ⟨h1, h2⟩ := hr
  refine ⟨?_, fun hd => h2 ((deviated_append h r).2 (Or.inl hd))⟩
  by_contra hne
  rw [mode_succ_of_ne σ pen P n h r hne] at h1
  exact hne h1
theorem ac (n : ℕ) :
    ((histLaw (sq σ pen P) pen n).restrict (Mset σ pen P n)).map (Phi σ pen P n) ≤
      histLaw σ pen n := by
  induction n with
  | zero =>
    have : Phi σ pen P 0 = id := by funext h; rfl
    rw [this, Measure.map_id, histLaw_zero, histLaw_zero]
    exact Measure.restrict_le_self
  | succ n ih =>
    rw [Measure.le_iff]
    intro N hN
    have hPm := measurable_Phi σ pen P (n + 1)
    have hMm := measurableSet_Mset σ pen P (n + 1)
    have happ := measurable_append (Θ := Θ) (A := A) (S := S) n
    haveI := isProbabilityMeasure_histLaw (sq σ pen P) pen n
    haveI := isProbabilityMeasure_histLaw σ pen n
    rw [Measure.map_apply hPm hN, Measure.restrict_apply (hPm hN), histLaw_succ, histLaw_succ,
      Measure.map_apply happ ((hPm hN).inter hMm), Measure.map_apply happ hN,
      Measure.compProd_apply (happ ((hPm hN).inter hMm)), Measure.compProd_apply (happ hN)]
    set φ : Hist Θ A S n → ℝ≥0∞ := fun g =>
      stepKernel σ pen RStrategy.obey n g
        (Prod.mk g ⁻¹' ((fun p : Hist Θ A S n × Rec Θ A S => p.1.append p.2) ⁻¹' N)) with hφ
    have hφm : Measurable φ := Kernel.measurable_kernel_prodMk_left (happ hN)
    have hpt : ∀ h : Hist Θ A S n,
        stepKernel (sq σ pen P) pen RStrategy.obey n h
          (Prod.mk h ⁻¹' ((fun p : Hist Θ A S n × Rec Θ A S => p.1.append p.2) ⁻¹'
            (Phi σ pen P (n + 1) ⁻¹' N ∩ Mset σ pen P (n + 1)))) ≤
          (Mset σ pen P n).indicator (fun h => φ (Phi σ pen P n h)) h := by
      intro h
      by_cases hM : h ∈ Mset σ pen P n
      · rw [indicator_of_mem hM]
        obtain ⟨hm, hd⟩ := hM
        set g := Phi σ pen P n h with hgdef
        have hg : ¬ Deviated g := (deviated_Phi σ pen P n h).not.2 hd
        have hT1 : MeasurableSet (Prod.mk h ⁻¹' ((fun p : Hist Θ A S n × Rec Θ A S =>
            p.1.append p.2) ⁻¹' (Phi σ pen P (n + 1) ⁻¹' N ∩ Mset σ pen P (n + 1)))) :=
          measurable_prodMk_left (happ ((hPm hN).inter hMm))
        have hT2 : MeasurableSet (Prod.mk g ⁻¹' ((fun p : Hist Θ A S n × Rec Θ A S =>
            p.1.append p.2) ⁻¹' N)) := measurable_prodMk_left (happ hN)
        simp only [hφ]
        rw [stepKernel_obey' _ pen n h hd, stepKernel_obey' σ pen n g hg,
          sq_stage_sigma σ pen P n h hm,
          Measure.bind_apply hT1 measurable_recLaw.aemeasurable,
          Measure.bind_apply hT2 measurable_recLaw.aemeasurable]
        refine lintegral_mono fun z => ?_
        rw [recLaw_apply z _ hT1, recLaw_apply z _ hT2]
        set p := pS σ pen P n g z
        have hT' : MeasurableSet {y : S × unitInterval |
            g.append ((z.1, z.2, z.2, y.1, y.2) : Rec Θ A S) ∈ N} :=
          (measurable_app_y g z.1 z.2 z.2) hN
        refine le_trans (measure_mono ?_) (measure_split_high (E.signalKernel z.1) p
          (pS_nonneg σ pen P n g z) (pS_le_one σ pen P n g z) _ hT')
        intro y hy
        simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq] at hy
        obtain ⟨hy1, hy2, -⟩ := hy
        refine ⟨?_, ?_⟩
        · by_contra hle
          push Not at hle
          rw [mode_succ_switch σ pen P n h _ hm (Or.inr hle)] at hy2
          omega
        · show g.append _ ∈ N
          rw [Phi_succ_obey] at hy1
          exact hy1
      · rw [indicator_of_notMem hM]
        refine le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)
        intro r hr
        exact hM (mem_Mset_of_succ σ pen P n h r hr.2)
    calc ∫⁻ h, stepKernel (sq σ pen P) pen RStrategy.obey n h
          (Prod.mk h ⁻¹' ((fun p : Hist Θ A S n × Rec Θ A S => p.1.append p.2) ⁻¹'
            (Phi σ pen P (n + 1) ⁻¹' N ∩ Mset σ pen P (n + 1)))) ∂histLaw (sq σ pen P) pen n
        ≤ ∫⁻ h, (Mset σ pen P n).indicator (fun h => φ (Phi σ pen P n h)) h
            ∂histLaw (sq σ pen P) pen n := lintegral_mono hpt
      _ = ∫⁻ h in Mset σ pen P n, φ (Phi σ pen P n h) ∂histLaw (sq σ pen P) pen n :=
          lintegral_indicator (measurableSet_Mset σ pen P n) _
      _ = ∫⁻ g, φ g ∂(((histLaw (sq σ pen P) pen n).restrict (Mset σ pen P n)).map
            (Phi σ pen P n)) := (lintegral_map hφm (measurable_Phi σ pen P n)).symm
      _ ≤ ∫⁻ g, φ g ∂histLaw σ pen n := lintegral_mono' ih le_rfl
end AC
end SQ
end PPA
end PayPersuade
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S] [MeasurableSingletonClass S]
variable {E : Env Θ A S} {μ₀ : Belief Θ}
namespace SQ
lemma not_deviated_cut {m n : ℕ} (hle : m ≤ n) (h : Hist Θ A S n) (hd : ¬ Deviated h) :
    ¬ Deviated (cut m h) := by
  rintro ⟨i, hi⟩
  exact hd ⟨⟨min (i : ℕ) n, Finset.mem_Iic.2 (min_le_right _ _)⟩, hi⟩
lemma extends_hist (x : Path Θ A S) {s t : ℕ} (hle : s ≤ t) : Extends (x.hist t) (x.hist s) :=
  ⟨hle, rfl⟩
variable (σ : Contract E μ₀) (pen : PenalCode Θ A S) (D : (n : ℕ) → Hist Θ A S n → ℝ)
variable (P : PBData E μ₀ σ pen D)
lemma intIC_sq (hDloc : ∀ n (h h' : Hist Θ A S n) (r : Rec Θ A S),
      D (n + 1) (h.append r) = D (n + 1) (h'.append r))
    (hic : IntIC σ pen D) : IntIC (sq σ pen P) pen D := by
  intro n
  set Q : Hist Θ A S n → Prop := fun g => ∀ᵐ z ∂(σ.stage n g), ∀ b : A, b ≠ z.2 →
    devVal E D n g z.1 z.2 b ≤ obeyValue σ pen n g z.1 z.2 with hQ
  have h0 : histLaw σ pen n {g | ¬ Q g} = 0 := ae_iff.1 (hic n)
  set N := toMeasurable (histLaw σ pen n) {g | ¬ Q g}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : histLaw σ pen n N = 0 := by rw [measure_toMeasurable]; exact h0
  have hsub : {g | ¬ Q g} ⊆ N := subset_toMeasurable _ _
  have hPm := measurable_Phi σ pen P n
  have hzero : histLaw (sq σ pen P) pen n (Phi σ pen P n ⁻¹' N ∩ Mset σ pen P n) = 0 := by
    have := ac σ pen P n
    have h1 := (Measure.le_iff'.1 this) N
    rw [Measure.map_apply hPm hNm, Measure.restrict_apply (hPm hNm), hN0] at h1
    exact le_antisymm h1 (zero_le)
  have hae : ∀ᵐ h ∂histLaw (sq σ pen P) pen n,
      h ∉ Phi σ pen P n ⁻¹' N ∩ Mset σ pen P n := measure_eq_zero_iff_ae_notMem.1 hzero
  filter_upwards [hae, ae_notDeviated_histLaw (sq σ pen P) pen n] with h hh hd
  rcases hmode : mode σ pen P n h with _ | m
  · 
    have hQh : Q (Phi σ pen P n h) := by
      by_contra hq
      exact hh ⟨hsub hq, hmode, hd⟩
    rw [sq_stage_sigma σ pen P n h hmode]
    filter_upwards [hQh] with z hz b hb
    have e1 : devVal E D n h z.1 z.2 b = devVal E D n (Phi σ pen P n h) z.1 z.2 b := by
      unfold devVal
      congr 2
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact hDloc n h _ _
    rw [e1, obey_eq σ pen P n h hmode hd z]
    exact hz b hb
  · 
    obtain ⟨hle, hanc⟩ := mode_anchor σ pen P n m h hmode
    have hdm : ¬ Deviated (cut m h) := not_deviated_cut hle h hd
    have hg : ¬ Deviated (Phi σ pen P m (cut m h)) := (deviated_Phi σ pen P m _).not.2 hdm
    have := P.ic (sq σ pen P) m (Phi σ pen P m (cut m h)) (cut m h)
      (qf σ pen P m (Phi σ pen P m (cut m h))) (qf_nonneg σ pen P m _) (qf_le_one σ pen P m _)
      hg hdm (follows_pb σ pen P m (cut m h) hanc) n h ⟨hle, (cut_eq_frestrictLe₂ hle h).symm⟩ hd
    rw [sq_stage_pb σ pen P n m h hmode]
    exact this
lemma mode_ne_of_transfer (τ : ℕ) (x : Path Θ A S)
    (hpos : 0 < transferFlow (sq σ pen P) τ x) : mode σ pen P (τ + 1) (x.hist (τ + 1)) ≠ 0 := by
  unfold transferFlow paidTransfer at hpos
  split_ifs at hpos with hdev
  · exact absurd hpos (lt_irrefl _)
  push Not at hdev
  rw [hist_succ]
  by_cases hm : mode σ pen P τ (x.hist τ) = 0
  · rw [sq_transfer_sigma σ pen P τ _ hm] at hpos
    have hp := pS_eq_one_of_that_pos σ pen P τ _ _ hpos
    have hs : SwitchCond σ pen P τ (Phi σ pen P τ (x.hist τ)) (x.rec τ) := by
      right
      show (((x.rec τ).2.2.2.2 : unitInterval) : ℝ) ≤ pS σ pen P τ _ ((x.rec τ).post, (x.rec τ).recAct)
      rw [hp]; exact ((x.rec τ).2.2.2.2).2.2
    rw [mode_succ_switch σ pen P τ _ _ hm hs]; omega
  · rw [mode_succ_of_ne σ pen P τ _ _ hm]; exact hm
end SQ
open SQ in
theorem squeeze (σ : Contract E μ₀) (pen : PenalCode Θ A S) (D : (n : ℕ) → Hist Θ A S n → ℝ)
    (hDm : ∀ n, Measurable (D n)) (hDb : ∃ B, ∀ n h, |D n h| ≤ B)
    (hDloc : ∀ n (h h' : Hist Θ A S n) (r : Rec Θ A S),
      D (n + 1) (h.append r) = D (n + 1) (h'.append r))
    (hpen : PenalBound E μ₀ pen D) (P : PBData E μ₀ σ pen D) (hic : IntIC σ pen D) :
    ∃ σ' : Contract E μ₀, Obedient σ' pen ∧ senValue σ' pen = senValue σ pen ∧
      (∀ τ ς, τ < ς → ∀ᵐ x ∂pathLaw σ' pen RStrategy.obey,
        0 < transferFlow σ' τ x → P.expP (σ'.experiment ς (x.hist ς))) ∧
      (∀ n (h : Hist Θ A S n),
        (∃ g : Hist Θ A S n, σ'.experiment n h = σ.experiment n g) ∨
          P.expP (σ'.experiment n h)) := by
  refine ⟨sq σ pen P, ?_, ?_, ?_, ?_⟩
  · exact obedient_of_intIC _ pen D hDm hDb hpen (intIC_sq σ pen D P hDloc hic)
  · rw [senValue_eq_integral, senValue_eq_integral, histLaw_zero, histLaw_zero]
    rw [← histLaw_zero (sq σ pen P) pen]
    refine integral_congr_ae ?_
    filter_upwards [ae_notDeviated_histLaw (sq σ pen P) pen 0] with h hd
    exact VS_eq σ pen P 0 h rfl hd
  · intro τ ς hτς
    refine Eventually.of_forall fun x hpos => ?_
    have h1 := mode_ne_of_transfer σ pen D P τ x hpos
    have h2 : mode σ pen P ς (x.hist ς) = mode σ pen P (τ + 1) (x.hist (τ + 1)) :=
      mode_extends σ pen P (extends_hist x hτς) h1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (h2 ▸ h1 : mode σ pen P ς (x.hist ς) ≠ 0)
    unfold Contract.experiment
    rw [sq_stage_pb σ pen P ς m _ hm]
    exact P.exp m ς _ _
  · intro n h
    rcases hmode : mode σ pen P n h with _ | m
    · left
      refine ⟨Phi σ pen P n h, ?_⟩
      unfold Contract.experiment
      rw [sq_stage_sigma σ pen P n h hmode]
    · right
      unfold Contract.experiment
      rw [sq_stage_pb σ pen P n m h hmode]
      exact P.exp m n _ _
end PPA
end PayPersuade
end


