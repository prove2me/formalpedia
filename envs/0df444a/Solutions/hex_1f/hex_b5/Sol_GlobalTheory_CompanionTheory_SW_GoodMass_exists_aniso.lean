-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GoodMass.exists_aniso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:41:24.572278+00:00
-- url     : https://prove2.me/submissions/e6ae5c97-2608-44d2-8a05-c35ac0818d24

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_8a.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SplitAnisotropic
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_8d.hex_b2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsGramFiberMeasuresStatement
import Definitions.hex_32.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlacesStatement
import Definitions.hex_37.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAllStatement
import Definitions.hex_ac.hex_b9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberMeasuresAgreeAlmostAllStatement
import Definitions.hex_8e.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesCongruentTargetAlmostAllStatement
import Definitions.hex_fd.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBlockOneAlmostAllStatement
import Definitions.hex_4d.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankZeroGramFiberMeasureStatement
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Theorems.hex_c4.hex_82.Thm_GlobalTheory_CompanionTheory_SW_GoodMass_exists_moved
import Theorems.hex_06.hex_50.Thm_GlobalTheory_CompanionTheory_SW_GoodMass_fixed_mem
import Theorems.hex_71.hex_34.Thm_GlobalTheory_CompanionTheory_SW_GoodMass_hE_add_left
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_CompanionTheory_SW_GoodMass_hE_add_right
import Theorems.hex_9d.hex_77.Thm_GlobalTheory_CompanionTheory_SW_GoodMass_hE_smul_left
import Theorems.hex_ee.hex_31.Thm_GlobalTheory_CompanionTheory_SW_GoodMass_hE_smul_right
import Theorems.hex_22.hex_f5.Thm_GlobalTheory_CompanionTheory_SW_GoodMass_hE_single
import Theorems.hex_4a.hex_bf.Thm_GlobalTheory_CompanionTheory_SW_GoodMass_hE_self_fixed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_17.Thm_GlobalTheory_CompanionTheory_SW_HermRep_hE_add_left
import Theorems.hex_08.hex_9c.Thm_GlobalTheory_CompanionTheory_SW_HermRep_hE_add_right
import Theorems.hex_5a.hex_5f.Thm_GlobalTheory_CompanionTheory_SW_HermRep_hE_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GoodMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E}
namespace GlobalTheory.CompanionTheory.SW.GoodMass
theorem _root_.solution (hcm : IsCMExt F E σ) {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (hT : ∀ a b, σ (T b a) = T a b) (hdet : T.det ≠ 0) :
    ∃ (x : Fin (n + 1) → E) (t : F), t ≠ 0 ∧ hE σ T x x = algebraMap F E t := by
  by_contra hno
  push_neg at hno
  have hinv : ∀ y, σ (σ y) = y := by
    intro y
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    apply w.embedding.injective
    rw [hcm.2.2.2, hcm.2.2.2, star_star]
  have h1 : ∀ x, hE σ T x x = 0 := by
    intro x
    obtain ⟨t, ht⟩ := fixed_mem hcm _ (hE_self_fixed T hT x hinv)
    by_cases h0 : t = 0
    · rw [← ht, h0, map_zero]
    · exact absurd ht.symm (hno x t h0)
  have h2 : ∀ x y, hE σ T x y + hE σ T y x = 0 := by
    intro x y
    have := h1 (x + y)
    rw [hE_add_left, hE_add_right, hE_add_right, h1 x, h1 y] at this
    linear_combination this
  obtain ⟨c, hc⟩ := exists_moved hcm
  have h3 : ∀ x y, hE σ T x y = 0 := by
    intro x y
    have e := h2 (c • x) y
    rw [hE_smul_left, hE_smul_right] at e
    have e' : (σ c - c) * hE σ T x y = 0 := by
      linear_combination e - c * h2 x y
    exact (mul_eq_zero.1 e').resolve_left (sub_ne_zero.2 hc)
  apply hdet
  have hz : T = 0 := by
    ext i j
    rw [← hE_single (σ := σ) T i j, h3]
    rfl
  rw [hz, Matrix.det_zero]
end GlobalTheory.CompanionTheory.SW.GoodMass
