-- Prove2me | solution 1 for GevreyGibbsSep.quantum_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:38:09.830913+00:00
-- url     : https://prove2.me/submissions/07299e02-851b-45bc-9061-e99d6e831280

import Definitions.hex_72.hex_de.Def_GevreyGibbsSep_QLibAlg
import Definitions.hex_40.hex_fc.Def_GevreyGibbsSep_QLibQuad
import Definitions.hex_62.hex_d7.Def_GevreyGibbsSep_GibbsClass

section
open MeasureTheory
open scoped ENNReal

namespace GevreyGibbsSep.QA

open GevreyGibbsSep.QI GevreyGibbsSep.QC GevreyGibbsSep.QG

def enc {d n K : ℕ} (k : Fin d) (j : Fin (n + 1)) (p : Fin K) : Fin (d * ((n + 1) * K)) :=
  finProdFinEquiv (k, finProdFinEquiv (j, p))

noncomputable def qpts (d G n K : ℕ) (t : Fin (d * ((n + 1) * K))) (i : Fin d → Fin G) :
    Fin d → ℝ :=
  QQ.pathPt (QT.corner d G i) (finProdFinEquiv.symm t).1
    (((((finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2 : ℕ) : ℝ)
      + (((finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1 : ℕ) : ℝ) / (n : ℝ))
      * (QT.corner d G i (finProdFinEquiv.symm t).1 / (K : ℝ)))

noncomputable def Qv (d G n K : ℕ) (ω : Fin (n + 1) → ℝ) (β : ℝ) (i : Fin d → Fin G)
    (arr : Fin (d * ((n + 1) * K)) → (Fin d → ℝ)) : ℝ :=
  ∑ k, ∑ p : Fin K, ∑ j : Fin (n + 1),
    (QT.corner d G i k / K) * ω j * (β * arr (enc k j p) k)

theorem Qv_eq (d G n K : ℕ) (ω : Fin (n + 1) → ℝ) (β : ℝ) (E : (Fin d → ℝ) → ℝ)
    (i : Fin d → Fin G) :
    Qv d G n K ω β i (arrE (qpts d G n K) E i)
      = QQ.quadPot n K ω (fun y k => fderiv ℝ (fun x => β * E x) y (Pi.single k 1))
          (QT.corner d G i) := by
  have hf : ∀ y, fderiv ℝ (fun x => β * E x) y = β • fderiv ℝ E y := by
    intro y
    have : (fun x => β * E x) = β • E := rfl
    rw [this, fderiv_const_smul_field]; rfl
  unfold Qv QQ.quadPot
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro j _
  simp only [arrE, qpts, enc, Equiv.symm_apply_apply, grad, hf]
  rfl

theorem corner_mem (d G : ℕ) (hG : 1 ≤ G) (i : Fin d → Fin G) :
    QT.corner d G i ∈ periodCube d := by
  apply QT.gridBox_subset_cube d G hG i
  simp only [QT.gridBox, QT.corner, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
  intro k
  have := QT.h_pos hG
  exact ⟨le_rfl, by nlinarith⟩

theorem exp_small (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) : Real.exp (ε / 4) - 1 ≤ ε / 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := ε / 4) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_le] at h
  nlinarith [h.2]

theorem half_pow_le (ε : ℝ) (hε : 0 < ε) : (1 / 2 : ℝ) ^ Rr ε ≤ ε / 2 := by
  have h1 : (2 : ℝ) / ε ≤ 2 ^ (Rr ε) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (Nat.le_ceil (Real.logb 2 (2 / ε)))
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at this
    exact this
  rw [div_pow, one_pow]
  rw [div_le_iff₀ (by positivity)]
  have e : ε / 2 * (2 / ε) = 1 := by field_simp
  calc (1 : ℝ) = ε / 2 * (2 / ε) := e.symm
    _ ≤ ε / 2 * 2 ^ Rr ε := mul_le_mul_of_nonneg_left h1 (by positivity)

end GevreyGibbsSep.QA

open GevreyGibbsSep GevreyGibbsSep.QA GevreyGibbsSep.QI GevreyGibbsSep.QC in
theorem solution :
    ∀ s : ℝ, 1 < s → ∀ c₁ : ℝ, 0 < c₁ →
    ∃ Cq : ℝ, ∃ mq : ℕ, 0 < Cq ∧
    ∀ d : ℕ, 0 < d → ∀ α : ℝ, 1 ≤ α → ∀ ρ : ℝ, 0 < ρ → ρ * d ≤ c₁ →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (W : Type) (T : ℕ) (A : ℝ → FirstOrderQAlg d W T),
        (∀ β : ℝ, 0 < β → ∀ E : (Fin d → ℝ) → ℝ,
            (fun x => β * E x) ∈ GibbsClass d s α (1 / 2) ρ →
            tv (qOutputLaw (A β) E) (gibbs (fun x => β * E x)) ≤ ε) ∧
        (T : ℝ) ≤ Cq * F8 d s α (1 / 2) ρ ε * Real.log (α * d / ε) ^ mq := by
  intro s hs c₁ hc₁
  obtain ⟨Cn, hCn, hch⟩ := QQ.choose_params s hs
  refine ⟨QF.Cq s c₁ Cn, 1, QF.Cq_pos s c₁ Cn hc₁ hCn, ?_⟩
  intro d hd α hα ρ hρ hρd ε hε hε2
  have hd1 : 1 ≤ d := hd
  set η : ℝ := ε / 16 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n, K, hn, hK, herr, hnK⟩ := hch d hd1 ρ hρ η hη0 (by linarith)
  obtain ⟨ω, hω1, hω⟩ := QQ.lagrange_weights n hn
  set G : ℕ := ⌈(d : ℝ) * ((1 / 2) / ρ) * (2 * Real.pi) / η⌉₊ + 1 with hGdef
  have hG : 1 ≤ G := by omega
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hγ : (d : ℝ) * ((1 / 2) / ρ) * (2 * Real.pi / G) ≤ η := by
    have h1 : (d : ℝ) * ((1 / 2) / ρ) * (2 * Real.pi) / η ≤ G := by
      have := Nat.le_ceil ((d : ℝ) * ((1 / 2) / ρ) * (2 * Real.pi) / η)
      rw [hGdef]; push_cast; linarith
    rw [div_le_iff₀ hη0] at h1
    rw [show (d : ℝ) * ((1 / 2) / ρ) * (2 * Real.pi / G) = (d : ℝ) * ((1 / 2) / ρ) * (2 * Real.pi) / G
      by ring, div_le_iff₀ hGpos]
    linarith
  set M : ℕ := d * ((n + 1) * K) with hM
  obtain ⟨A, hA⟩ := global_alg hG (qpts d G n K) (fun β => Qv d G n K ω β) (QA.Kc α) (Rr ε) (Ld α)
  refine ⟨_, Ttot M (QA.Kc α) (Rr ε) (Ld α), A, ?_, ?_⟩
  · intro β _ E hVc
    set V : (Fin d → ℝ) → ℝ := fun x => β * E x with hVdef
    obtain ⟨hV, hGev, hosc⟩ := hVc
    haveI := QT.gibbs_isProbabilityMeasure V hV
    set Qg : (Fin d → Fin G) → ℝ := fun i => Qv d G n K ω β i (arrE (qpts d G n K) E i)
    have hQ : ∀ i, |Qg i - (V (QT.corner d G i) - V 0)| ≤ η := by
      intro i
      have e := Qv_eq d G n K ω β E i
      have := QQ.quadPot_error s (1 / 2) ρ hs (by norm_num) hρ V hV hGev n K hn hK ω hω1 hω
        (QT.corner d G i) (corner_mem d G hG i)
      simp only [Qg]; rw [e]; exact le_trans this herr
    have hlogα : 0 ≤ Real.log α := Real.log_nonneg hα
    have hup : ∀ i, Qg i ≤ Real.log α + η := by
      intro i; have := (abs_le.1 (hQ i)).2; have := hosc (QT.corner d G i) 0; linarith
    have hlow : ∀ i, -Qg i ≤ Real.log α + η := by
      intro i; have := (abs_le.1 (hQ i)).1; have := hosc 0 (QT.corner d G i); linarith
    have hspread : ∀ i j, Qg i - Qg j ≤ Real.log α + 2 * η := by
      intro i j
      have := (abs_le.1 (hQ i)).2; have := (abs_le.1 (hQ j)).1
      have := hosc (QT.corner d G i) (QT.corner d G j); linarith
    have hLip := fun x k => QQ.gradient_bound s (1 / 2) ρ hρ V hGev x k
    have htvg := QT.tv_gridLaw d G hG V hV ((1 / 2) / ρ) (by positivity) hLip Qg η hQ
    haveI := gridLaw_prob hG Qg
    apply QT.tv_le _ _ ε hε.le
    intro S hS
    rw [hA β E S hS]
    have hi := inst_bound hG (qpts d G n K) (Qv d G n K ω β) (QA.Kc α) (Rr ε) (Ld α) E (gibbs V)
      α η hα hη0.le (by linarith) hup hlow hspread (le_refl _) (Ld_spec α) S
    have hts := abs_le_tv (QT.gridLaw d G hG Qg) (gibbs V) S hS
    have hR := half_pow_le ε hε
    have hexp : Real.exp (2 * (η + d * ((1 / 2) / ρ) * (2 * Real.pi / G))) - 1 ≤ ε / 2 := by
      have : Real.exp (2 * (η + d * ((1 / 2) / ρ) * (2 * Real.pi / G))) ≤ Real.exp (ε / 4) :=
        Real.exp_le_exp.2 (by rw [hη] at hγ ⊢; linarith)
      linarith [exp_small ε hε hε2]
    linarith
  · have h1 : (Ttot M (QA.Kc α) (Rr ε) (Ld α) : ℝ)
        ≤ (QA.Kc α : ℝ) * (Rr ε) * 2 ^ (Ld α + 2) * (d * (((n + 1 : ℕ) : ℝ) * K)) := by
      have := Ttot_le M (QA.Kc α) (Rr ε) (Ld α)
      have h' : ((Ttot M (QA.Kc α) (Rr ε) (Ld α) : ℕ) : ℝ)
          ≤ ((QA.Kc α * Rr ε * 2 ^ (Ld α + 2) * M : ℕ) : ℝ) := by exact_mod_cast this
      rw [hM] at h'; push_cast at h' ⊢; linarith
    have h2 := QF.cost_bound s c₁ Cn hs hc₁ hCn d hd1 α hα ρ hρ hρd ε hε hε2
      (((n + 1 : ℕ) : ℝ) * K) (by positivity) hnK (QA.Kc α) (Rr ε) (Ld α)
      (Kc_le α hα) (Rr_le ε hε hε2) (Ld_le α hα)
    linarith
end
