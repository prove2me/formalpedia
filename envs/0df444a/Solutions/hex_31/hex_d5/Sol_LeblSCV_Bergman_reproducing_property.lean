-- Prove2me | solution 1 for LeblSCV.Bergman.reproducing_property
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:32:38.666522+00:00
-- url     : https://prove2.me/submissions/5f8693bf-26a8-4cd5-87a8-b4f0670377d9

import Mathlib
import Definitions.hex_8a.hex_7d.Def_LeblSCV_Bergman_bergmanKernel
import Theorems.hex_8c.hex_f5.Thm_LeblSCV_Bergman_sup_le_bergman_norm

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace LeblSCV.Bergman.Repro

open LeblSCV.Bergman

variable {n : ℕ} {U : Set (Fin n → ℂ)}

lemma holoRep_spec (F : bergmanSpace U) :
    DifferentiableOn ℂ (holoRep U F) U ∧
      ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] holoRep U F := by
  have h : ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧
      ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] g := F.2
  unfold holoRep
  rw [dif_pos h]
  exact h.choose_spec

/-- On an open set the holomorphic representative is unique. -/
lemma holoRep_eqOn_of_ae_eq (hU : IsOpen U) {F : bergmanSpace U} {g : (Fin n → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g U)
    (hFg : ((F : Lp ℂ 2 (volume.restrict U)) : (Fin n → ℂ) → ℂ) =ᵐ[volume.restrict U] g) :
    EqOn (holoRep U F) g U :=
  Measure.eqOn_open_of_ae_eq ((holoRep_spec F).2.symm.trans hFg) hU
    (holoRep_spec F).1.continuousOn hg.continuousOn

lemma holoRep_add (hU : IsOpen U) (F G : bergmanSpace U) :
    EqOn (holoRep U (F + G)) (holoRep U F + holoRep U G) U := by
  refine holoRep_eqOn_of_ae_eq hU ((holoRep_spec F).1.add (holoRep_spec G).1) ?_
  rw [Submodule.coe_add]
  exact (Lp.coeFn_add _ _).trans ((holoRep_spec F).2.add (holoRep_spec G).2)

lemma holoRep_smul (hU : IsOpen U) (c : ℂ) (F : bergmanSpace U) :
    EqOn (holoRep U (c • F)) (c • holoRep U F) U := by
  refine holoRep_eqOn_of_ae_eq hU ((holoRep_spec F).1.const_smul c) ?_
  rw [Submodule.coe_smul]
  exact (Lp.coeFn_smul _ _).trans ((holoRep_spec F).2.const_smul c)

/-- The inner product of `A²(U)` as an integral of holomorphic representatives. -/
lemma inner_eq_integral (F G : bergmanSpace U) :
    ⟪F, G⟫_ℂ = ∫ ζ in U, holoRep U G ζ * (starRingEnd ℂ) (holoRep U F ζ) := by
  rw [Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(holoRep_spec F).2, (holoRep_spec G).2] with ζ h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- Point evaluation as a continuous linear functional on `A²(U)` (Lemma 5.2.1). -/
noncomputable def evalCLM (hU : IsOpen U) (hc : IsConnected U) {z : Fin n → ℂ} (hz : z ∈ U) :
    bergmanSpace U →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun F => holoRep U F z
      map_add' := fun F G => holoRep_add hU F G hz
      map_smul' := fun c F => holoRep_smul hU c F hz }
    (by
      obtain ⟨C, hC⟩ := (sup_le_bergman_norm hU hc isCompact_singleton
        (singleton_subset_iff.2 hz)).1
      exact ⟨C, fun F => hC F z (mem_singleton z)⟩)

/-- Riesz representation of point evaluation. -/
lemma exists_representer (hU : IsOpen U) (hc : IsConnected U) {z : Fin n → ℂ} (hz : z ∈ U) :
    ∃ k : bergmanSpace U, ∀ f : bergmanSpace U,
      holoRep U f z = ∫ ζ in U, holoRep U f ζ * (starRingEnd ℂ) (holoRep U k ζ) := by
  have := (sup_le_bergman_norm hU hc isCompact_singleton (singleton_subset_iff.2 hz)).2
  refine ⟨(InnerProductSpace.toDual ℂ (bergmanSpace U)).symm (evalCLM hU hc hz), fun f => ?_⟩
  rw [← inner_eq_integral, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The defining property of `k_z = bergmanRepresenter U z`, in inner-product form. -/
lemma inner_bergmanRepresenter (hU : IsOpen U) (hc : IsConnected U) {z : Fin n → ℂ}
    (hz : z ∈ U) (f : bergmanSpace U) : ⟪bergmanRepresenter U z, f⟫_ℂ = holoRep U f z := by
  have h := exists_representer hU hc hz
  rw [inner_eq_integral]
  unfold bergmanRepresenter
  rw [dif_pos h]
  exact (h.choose_spec f).symm

theorem reproducing_property' (hU_open : IsOpen U) (hc : IsConnected U) (f : bergmanSpace U)
    {z : Fin n → ℂ} (hz : z ∈ U) :
    Integrable (fun ζ => holoRep U f ζ * bergmanKernel U z ζ) (volume.restrict U) ∧
      holoRep U f z = ∫ ζ in U, holoRep U f ζ * bergmanKernel U z ζ := by
  set k := bergmanRepresenter U z
  have hk : ∀ ζ, bergmanKernel U z ζ = (starRingEnd ℂ) (holoRep U k ζ) := fun ζ => rfl
  simp_rw [hk]
  refine ⟨?_, ?_⟩
  · refine (L2.integrable_inner (k : Lp ℂ 2 (volume.restrict U)) (f : Lp ℂ 2 _)).congr ?_
    filter_upwards [(holoRep_spec f).2, (holoRep_spec k).2] with ζ h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  · rw [← inner_eq_integral, inner_bergmanRepresenter hU_open hc hz]

end LeblSCV.Bergman.Repro

open MeasureTheory LeblSCV.Bergman

theorem solution {n : ℕ} {U : Set (Fin n → ℂ)} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) (f : bergmanSpace U) {z : Fin n → ℂ} (hz : z ∈ U) :
    Integrable (fun ζ => holoRep U f ζ * bergmanKernel U z ζ) (volume.restrict U) ∧
      holoRep U f z = ∫ ζ in U, holoRep U f ζ * bergmanKernel U z ζ :=
  LeblSCV.Bergman.Repro.reproducing_property' hU_open hU_conn f hz
