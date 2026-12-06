-- Prove2me | solution 1 for PI.AprimeInfW.cayValId_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:07:26.911159+00:00
-- url     : https://prove2.me/submissions/4489caf5-db64-4e2b-a402-504096ea8f60

import Mathlib
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_3d.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpTop
import Definitions.hex_a6.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayValId
import Theorems.hex_3a.hex_36.Thm_P2M_PI_AprimeInfW_CVI_expR_zero__831a452e5c24
import Theorems.hex_b7.hex_fb.Thm_PI_AprimeInfW_CVI_expDens_gen
import Theorems.hex_e4.hex_67.Thm_PI_AprimeInfW_CVI_ratio_tendsto
import Theorems.hex_bb.hex_e3.Thm_PI_AprimeInfW_expR_val
import Theorems.hex_cd.hex_2c.Thm_PI_AprimeInfW_lieSkew_holds
import Theorems.hex_d6.hex_21.Thm_PI_AprimeInfW_sumLPres_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Filter Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped ENNReal
open CVI
theorem solution : CayValId := by
  intro n ε hG r₀ hr₀ f₀ hfm hfc hf
  classical
  let L₀ := (stdOrthonormalBasis ℝ (gLie ε)).repr.symm
  let L₁ := (stdOrthonormalBasis ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool)))).repr.symm
  have hmh : gLie ε ⊔ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool))) = gLie ε := sup_bot_eq _
  have horth : ∀ x ∈ gLie ε, ∀ y ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool))), inner ℝ x y = 0 := by
    intro x _ y hy; rw [(Submodule.mem_bot ℝ).1 hy, inner_zero_right]
  obtain ⟨r, hr, D, hDc, hD0, -, hD⟩ := expDens_gen ε r₀ hr₀ f₀ hfm hfc hf _ _ hmh horth _ _ L₀ L₁
  obtain ⟨-, hpres⟩ := sumLPres_holds n ε _ _ hmh horth _ _ L₀ L₁
  set Ls := sumL ε _ _ hmh L₀ L₁ with hLs
  have hy0 : ∀ y, ((L₁ y : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool)))) :
      EuclideanSpace ℝ (Fin n × Fin n × Bool)) = 0 := fun y => (Submodule.mem_bot ℝ).1 (L₁ y).2
  have hyz : ∀ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool))))),
      y = 0 := fun y => by
    have h1 : L₁ y = 0 := Subtype.ext (hy0 y)
    have h2 := congrArg L₁.symm h1
    rwa [LinearIsometryEquiv.symm_apply_apply, map_zero] at h2
  have hLsv : ∀ p, ((Ls p : gLie ε) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) =
      ((L₀ p.1 : gLie ε) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) := fun p => by
    show ((L₀ p.1 : gLie ε) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) + (L₁ p.2 : EuclideanSpace ℝ _) = _
    rw [hy0, add_zero]
  have hnorm : ∀ p, ‖Ls p‖ = ‖p‖ := fun p => by
    have e1 : ‖Ls p‖ = ‖L₀ p.1‖ := by
      show ‖((Ls p : gLie ε) : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ =
        ‖((L₀ p.1 : gLie ε) : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖
      rw [hLsv]
    rw [e1, LinearIsometryEquiv.norm_map, Prod.norm_def, hyz p.2, norm_zero, max_eq_left (norm_nonneg _)]
  have hball : ∀ ρ, Ls '' ball 0 ρ = ball (0 : gLie ε) ρ := fun ρ => by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_ball_zero_iff, hnorm]; exact mem_ball_zero_iff.1 hp
    · intro hx
      refine ⟨(L₀.symm x, 0), ?_, ?_⟩
      · have e : Ls (L₀.symm x, 0) = x := by
          apply Subtype.ext; rw [hLsv]; simp
        rw [mem_ball_zero_iff, ← hnorm, e]; exact mem_ball_zero_iff.1 hx
      · apply Subtype.ext; rw [hLsv]; simp
  have hexp : ∀ ρ, (fun p : EuclideanSpace ℝ (Fin (Module.finrank ℝ (gLie ε))) × EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool))))) =>
      expR ε ((L₀ p.1 : gLie ε) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) *
        expR ε ((L₁ p.2 : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool)))) :
          EuclideanSpace ℝ (Fin n × Fin n × Bool))) '' ball 0 ρ = expSet ε (ball 0 ρ) := fun ρ => by
    ext g
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨Ls p, by rw [← hball]; exact ⟨p, hp, rfl⟩, ?_⟩
      dsimp only
      rw [hy0, expR_zero', mul_one, hLsv]
      show (((expR ε _ : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = _
      exact expR_val ε _ (lieSkew_holds n ε _ (L₀ p.1).2)
    · rintro ⟨x, hx, hgx⟩
      refine ⟨(L₀.symm x, 0), ?_, ?_⟩
      · rw [mem_ball_zero_iff, ← hnorm]
        have e : Ls (L₀.symm x, 0) = x := by
          apply Subtype.ext; rw [hLsv]; simp
        rw [e]; exact mem_ball_zero_iff.1 hx
      · simp only [hy0, expR_zero', mul_one, LinearIsometryEquiv.apply_symm_apply]
        apply Subtype.ext; apply Units.ext
        rw [expR_val ε _ (lieSkew_holds n ε _ x.2)]
        exact hgx.symm
  have hvol : ∀ ρ, volume (ball (0 : gLie ε) ρ) = volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (gLie ε))) × EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool)))))) ρ) :=
    fun ρ => by
      have := (hpres (ball 0 ρ) measurableSet_ball).2 (fun _ => 1) measurable_const
      rw [hball] at this
      simpa using this
  have hHaar : (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ (gLie ε))) × EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool))))))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hT := ratio_tendsto (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ (gLie ε))) × EuclideanSpace ℝ (Fin (Module.finrank ℝ ↥(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Bool))))))) D hDc
  have hlim : Tendsto (ratioAt ε) (𝓝[>] 0) (𝓝 (max (D 0) 0)) := by
    refine hT.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hr) fun ρ hρ => ?_)
    rw [ratioAt, ← hexp, hD _ (ball_subset_ball hρ.2.le) measurableSet_ball, hvol]
  have hu := tendsto_nhds_unique hG.1 hlim
  rw [hD0] at hu
  rcases le_total (f₀ 0) 0 with h | h
  · rw [max_eq_right h] at hu; linarith [hG.2]
  · rw [max_eq_left h] at hu; exact hu.symm
