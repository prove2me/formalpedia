-- Prove2me | solution 1 for IncentInfoAcq.optimize_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:24:28.166002+00:00
-- url     : https://prove2.me/submissions/c46314a5-0579-4ab4-bac7-d892151a2eb2

import Definitions.hex_4e.hex_f4.Def_IncentInfoAcq_OptimalCutoff
import Theorems.hex_02.hex_91.Thm_IncentInfoAcq_closed_cutoff_choices
import Theorems.hex_d7.hex_8b.Thm_IncentInfoAcq_etaInv_finite
import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful
import Theorems.hex_73.hex_42.Thm_IncentInfoAcq_cutoff_comparison
open IncentInfoAcq Set Filter Topology MeasureTheory
private lemma cutoff_admissible (d : ℝ) : IsAdmissible (cutoff d) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  · intro x
    unfold cutoff
    split_ifs <;> norm_num
  · apply HasCompactSupport.is_zero_at_infty
    refine HasCompactSupport.intro (K := Icc (-|d|) |d|) isCompact_Icc ?_
    intro x hx
    unfold cutoff
    rw [if_neg]
    intro h
    apply hx
    rw [mem_Icc, ← abs_le]
    exact h.trans (le_abs_self d)
private lemma precision_at {F c : ℝ → ℝ} {l : ℝ}
    (h : IsGreatest {μ | IsBestPrecision F c μ} l) :
    precisionOf F c = if 0 ≤ F l - c l then l else 0 := by
  classical
  unfold precisionOf
  split
  · rename_i he
    obtain ⟨hmax,hpay⟩ := Classical.choose_spec he
    have hle := hmax.unique h
    rw [hle] at hpay ⊢
    exact (if_pos hpay).symm
  · rename_i he
    exact (if_neg (fun hp => he ⟨l,h,hp⟩)).symm

private lemma precision_nonneg (F c : ℝ → ℝ) : 0 ≤ precisionOf F c := by
  unfold precisionOf
  split
  · rename_i h
    exact (Classical.choose_spec h).1.1.1
  · rfl

private lemma best_of_pos {F c : ℝ → ℝ} (h : 0 < precisionOf F c) :
    IsBestPrecision F c (precisionOf F c) ∧ 0 ≤ F (precisionOf F c) - c (precisionOf F c) := by
  unfold precisionOf at *
  split at *
  · rename_i he
    simp only [dif_pos he]
    exact ⟨(Classical.choose_spec he).1.1,(Classical.choose_spec he).2⟩
  · exact (lt_irrefl _ h).elim

private lemma precision_ge {F c : ℝ → ℝ} (hwp : WellPosedFor F c) {l : ℝ} (hl : 0 ≤ l)
    (hIR : 0 ≤ F l - c l) (hIC : ∀ μ, 0 ≤ μ → μ < l → F μ - c μ ≤ F l - c l) :
    l ≤ precisionOf F c := by
  obtain ⟨m,hm⟩ := hwp
  have hb : IsBestPrecision F c m := hm.1
  have hmIR := hIR.trans (hb.2 l hl)
  rw [precision_at hm, if_pos hmIR]
  by_contra! hh
  have hopt : IsBestPrecision F c l := ⟨hl,fun x hx => (hb.2 x hx).trans (hIC m hb.1 hh)⟩
  exact hh.not_ge (hm.2 hopt)

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1)
    (c : ℝ → ℝ) (hc : LowerSemicontinuousOn c (Ici 0)) (hwp : WellPosed ϕ c)
    (hlim : ∃ L : ℝ, 1 < L ∧ ∀ᶠ μ in atTop, L ≤ c μ)
    (hpos : ∃ d : ℝ, 0 ≤ d ∧ 0 < inducedPrecision ϕ c (cutoff d)) :
    ∃ D : ℝ, IsDstar ϕ c D ∧ ∀ d : ℝ, 0 ≤ d →
      inducedPrecision ϕ c (cutoff d) ≤ inducedPrecision ϕ c (cutoff D) := by
  let p (d : ℝ) := inducedPrecision ϕ c (cutoff d)
  let k := etaInv ϕ 1
  have hk : 0 < k := (etaInv_finite ϕ hϕ).2.2
  have hp d : 0 ≤ p d := precision_nonneg .. 
  let F (d μ : ℝ) := E ϕ μ (cutoff d)
  have best {d : ℝ} (hd : 0 < p d) : IsBestPrecision (F d) c (p d) ∧
      0 ≤ F d (p d) - c (p d) := best_of_pos hd
  have inc d D (hd : 0 ≤ d) (hdD : d ≤ D) (h : 0 < p d) (hprod : p d * D ≤ k) :
      p d ≤ p D := by
    obtain ⟨hb,hir⟩ := best h
    have hcmp μ (hμ : 0 ≤ μ) (hle : μ ≤ p d) :
        F D μ - F d μ ≤ F D (p d) - F d (p d) :=
      (cutoff_comparison ϕ hϕ ha d D μ (p d) hd hdD hμ hle).1 hprod
    have hgain := hcmp 0 le_rfl h.le
    simp [F,E] at hgain
    apply precision_ge (hwp _ (cutoff_admissible D)) (hp d)
    · change 0 ≤ F D (p d) - c (p d)
      change E ϕ (p d) (cutoff d) ≤ E ϕ (p d) (cutoff D) at hgain
      dsimp [F] at hir ⊢
      linarith
    · intro μ hμ hlt
      have hh := hcmp μ hμ hlt.le
      have hbest := hb.2 μ hμ
      change F D μ - c μ ≤ F D (p d) - c (p d)
      linarith
  let S := {d : ℝ | 0 ≤ d ∧ Participates ϕ c (cutoff d)}
  have hS : IsClosed S := by
    simpa [S, Participates, ParticipatesFor] using
      closed_cutoff_choices ϕ hϕ c hc hlim univ isClosed_univ
  obtain ⟨d₀,hd₀,hp₀⟩ := hpos
  have hS₀ : d₀ ∈ S := ⟨hd₀,p d₀,best hp₀⟩
  obtain ⟨db,hdb⟩ : ∃ db, IsLeast S db :=
    ⟨_, hS.isLeast_csInf ⟨d₀,hS₀⟩ ⟨0,fun _ h => h.1⟩⟩
  let T := {d : ℝ | db ≤ d ∧ k ≤ p d * d}
  have prodpos {d : ℝ} (hd : 0 ≤ d) (hh : k ≤ p d * d) : 0 < p d := by
    by_contra! hn
    exact (hk.trans_le hh).not_ge (mul_nonpos_of_nonpos_of_nonneg hn hd)
  have hT : IsClosed T := by
    let K := {q : ℝ × ℝ | db ≤ q.1 ∧ k ≤ q.2 * q.1}
    have hK : IsClosed K := (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const (continuous_snd.mul continuous_fst))
    convert closed_cutoff_choices ϕ hϕ c hc hlim K hK using 1
    ext d
    constructor
    · rintro ⟨hd,hh⟩
      have hd0 := hdb.1.1.trans hd
      exact ⟨hd0,p d,⟨hd,hh⟩,best (prodpos hd0 hh)⟩
    · rintro ⟨hd,μ,⟨hdb',hh⟩,hb,hir⟩
      have hple : μ ≤ p d := precision_ge (hwp _ (cutoff_admissible d)) hb.1 hir
        (fun ν hν _ => hb.2 ν hν)
      exact ⟨hdb', hh.trans (mul_le_mul_of_nonneg_right hple hd)⟩
  have slide {d : ℝ} (hd : 0 ≤ d) (hh : 0 < p d) (hz : p d * d ≤ k) :
      k / p d ∈ T := by
    have hle : d ≤ k / p d := (le_div_iff₀ hh).2 (by linarith only [hz])
    have he : p d * (k / p d) = k := by field_simp
    have hi := inc d (k/p d) hd hle hh he.le
    exact ⟨(hdb.2 (show d ∈ S from ⟨hd,p d,best hh⟩)).trans hle,
      he.ge.trans (mul_le_mul_of_nonneg_right hi (div_nonneg hk.le hh.le))⟩
  have hTne : T.Nonempty := by
    rcases le_total k (p d₀ * d₀) with h|h
    · exact ⟨d₀,hdb.2 hS₀,h⟩
    · exact ⟨_,slide hd₀ hp₀ h⟩
  let D := sInf T
  have hD : IsLeast T D := hT.isLeast_csInf hTne ⟨db,fun _ h => h.1⟩
  have hD0 := hdb.1.1.trans hD.1.1
  have hDp := prodpos hD0 hD.1.2
  refine ⟨D,⟨db,hdb,hD⟩,?_⟩
  intro d hd
  change p d ≤ p D
  by_contra! hh
  have hdpos := hDp.trans hh
  rcases lt_or_ge d D with hdD|hdD
  · have hdbd := hdb.2 (show d ∈ S from ⟨hd,p d,best hdpos⟩)
    have hz : p d * d ≤ k := by
      by_contra! contra
      exact hdD.not_ge (hD.2 ⟨hdbd,contra.le⟩)
    have hDle := hD.2 (slide hd hdpos hz)
    have hi := inc d D hd hdD.le hdpos (by linarith only [(le_div_iff₀ hdpos).1 hDle])
    exact hh.not_ge hi
  · obtain ⟨hbd,hird⟩ := best hdpos
    obtain ⟨hbD,hirD⟩ := best hDp
    have hcmp := (cutoff_comparison ϕ hϕ ha D d (p D) (p d) hD0 hdD (hp D) hh.le).2 hD.1.2
    change F d (p d) - F D (p d) ≤ F d (p D) - F D (p D) at hcmp
    have h1 := hbd.2 (p D) (hp D)
    have h2 := hbD.2 (p d) (hp d)
    have he : F D (p D) - c (p D) = F D (p d) - c (p d) := by linarith
    apply hh.not_ge
    apply precision_ge (hwp _ (cutoff_admissible D)) (hp d)
    · exact he ▸ hirD
    · intro ν hν _
      exact (hbD.2 ν hν).trans he.le
