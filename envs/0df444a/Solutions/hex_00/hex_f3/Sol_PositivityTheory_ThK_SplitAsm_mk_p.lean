-- Prove2me | solution 1 for PositivityTheory.ThK.SplitAsm.mk_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:56.392912+00:00
-- url     : https://prove2.me/submissions/3c39586a-a0be-4fd5-94c4-fe36a8652116

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitAsm
import Theorems.hex_c5.hex_83.Thm_PositivityTheory_ThK_SplitAsm_extendOn
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
open PositivityTheory.KCo PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitDict PositivityTheory.ThK
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.ThK.SplitAsm
theorem _root_.solution {D M P : Type} [AddCommGroup P] [Module ℂ P] (SD : Submodule ℂ (D → ℂ)) (SM : Submodule ℂ (M → ℂ))
    (ι : (D → ℂ) →ₗ[ℂ] (M → ℂ)) (hι : Set.BijOn ι SD SM) (N : Submodule ℂ P) (f : (M → ℂ) → P)
    (hlin : ∀ Φ ∈ SM, ∀ Φ₁ ∈ SM, ∀ c : ℂ, f (Φ + c • Φ₁) = f Φ + c • f Φ₁) (hmem : ∀ Φ ∈ SM, f Φ ∈ N)
    (hon : ∀ y ∈ N, ∃ Φ ∈ SM, f Φ = y) :
    ∃ p : (D → ℂ) →ₗ[ℂ] N, (∀ φ ∈ SD, (p φ : P) = f (ι φ)) ∧ SD.map p = ⊤ := by
  classical
  let g : (D → ℂ) → N := fun φ => if h : ι φ ∈ SM then ⟨f (ι φ), hmem _ h⟩ else 0
  have hgS : ∀ φ ∈ SD, (g φ : P) = f (ι φ) := by
    intro φ hφ
    show ((if h : ι φ ∈ SM then (⟨f (ι φ), hmem _ h⟩ : N) else 0 : N) : P) = f (ι φ)
    rw [dif_pos (show ι φ ∈ SM from hι.mapsTo hφ)]
  obtain ⟨p, hp⟩ := extendOn SD g (by
    intro x hx y hy c
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_smul, hgS _ (SD.add_mem hx (SD.smul_mem c hy)), hgS _ hx, hgS _ hy,
      map_add, map_smul]
    exact hlin _ (hι.mapsTo hx) _ (hι.mapsTo hy) c)
  refine ⟨p, fun φ hφ => by rw [hp φ hφ]; exact hgS φ hφ, ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨Φ, hΦ, hfΦ⟩ := hon y.1 y.2
  obtain ⟨φ, hφ, hιφ⟩ := hι.surjOn hΦ
  refine ⟨φ, hφ, ?_⟩
  apply Subtype.ext
  rw [hp φ hφ, hgS φ hφ, hιφ, hfΦ]
end PositivityTheory.ThK.SplitAsm
