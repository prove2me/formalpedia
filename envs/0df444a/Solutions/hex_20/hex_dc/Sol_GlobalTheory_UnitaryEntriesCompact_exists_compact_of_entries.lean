-- Prove2me | solution 1 for GlobalTheory.UnitaryEntriesCompact.exists_compact_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:59:10.618082+00:00
-- url     : https://prove2.me/submissions/33400712-592b-4476-a9a6-f5e788e0ad47

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_9e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupBoundedEntriesCompact
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3a.hex_10.Thm_GlobalTheory_Mem_ClassFinite_exists_compact_of_entries
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_StabCompact_exists_compact_of_entries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.UnitaryEntriesCompact
open scoped Matrix
namespace GlobalTheory.UnitaryEntriesCompact
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 → ∀ K : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E), IsCompact K → ∃ C : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ J), IsCompact C ∧ ∀ g : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ J, (∀ i j, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat g i j ∈ K) → g ∈ C := by
  intro F E _ _ _ _ _ σ n J hJ K hK
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  have hJt : (Jᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
  obtain ⟨K', hK', hKe⟩ := GlobalTheory.StabCompact.exists_compact_of_entries (AF F) σ Jᵀ hJt K hK
  have hmem : ∀ g : UA σ J, g.1 ∈ HR (AF F) σ Jᵀ := by
    intro g
    have hg : ((g.1 : Matrix (Fin n) (Fin n) (AE F E)))ᵀ * incM F J * (g.1 : Matrix (Fin n) (Fin n) (AE F E)).map (cA σ) = incM F J := g.2
    show Formalism.UG.cT (sigR (AF F) σ) (g.1 : Matrix (Fin n) (Fin n) (AE F E)) * JR (AF F) Jᵀ * (g.1 : Matrix (Fin n) (Fin n) (AE F E)) = JR (AF F) Jᵀ
    have h1 : JR (F := F) (AF F) Jᵀ = (incM F J)ᵀ := rfl
    have h2 : Formalism.UG.cT (sigR (AF F) σ) (g.1 : Matrix (Fin n) (Fin n) (AE F E)) = (((g.1 : Matrix (Fin n) (Fin n) (AE F E))).map (cA σ))ᵀ := rfl
    rw [h1, h2]
    have := congrArg Matrix.transpose hg
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    rw [Matrix.mul_assoc]
    exact this
  let f : HA (AF F) σ Jᵀ → UA σ J := fun h => ⟨(h : HR (AF F) σ Jᵀ).1, by
    have hh : Formalism.UG.cT (sigR (AF F) σ) ((h : HR (AF F) σ Jᵀ).1 : Matrix (Fin n) (Fin n) (AE F E)) * JR (AF F) Jᵀ * ((h : HR (AF F) σ Jᵀ).1 : Matrix (Fin n) (Fin n) (AE F E)) = JR (AF F) Jᵀ := (h : HR (AF F) σ Jᵀ).2
    show (((h : HR (AF F) σ Jᵀ).1 : Matrix (Fin n) (Fin n) (AE F E)))ᵀ * incM F J * ((h : HR (AF F) σ Jᵀ).1 : Matrix (Fin n) (Fin n) (AE F E)).map (cA σ) = incM F J
    have h1 : JR (F := F) (AF F) Jᵀ = (incM F J)ᵀ := rfl
    have h2 : Formalism.UG.cT (sigR (AF F) σ) ((h : HR (AF F) σ Jᵀ).1 : Matrix (Fin n) (Fin n) (AE F E)) = ((((h : HR (AF F) σ Jᵀ).1 : Matrix (Fin n) (Fin n) (AE F E))).map (cA σ))ᵀ := rfl
    rw [h1, h2] at hh
    have := congrArg Matrix.transpose hh
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc] at this⟩
  have hf : Continuous f := by
    show Continuous fun h : HR (AF F) σ Jᵀ => (⟨h.1, _⟩ : UA σ J)
    exact continuous_subtype_val.subtype_mk _
  refine ⟨f '' K', hK'.image hf, fun g hg => ?_⟩
  refine ⟨(⟨g.1, hmem g⟩ : HR (AF F) σ Jᵀ), hKe _ (fun i j => hg i j), rfl⟩
end GlobalTheory.UnitaryEntriesCompact
