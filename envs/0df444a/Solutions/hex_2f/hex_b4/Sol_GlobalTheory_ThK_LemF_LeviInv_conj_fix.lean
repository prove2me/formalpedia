-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.LeviInv.conj_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:51:30.999353+00:00
-- url     : https://prove2.me/submissions/7fcccd1f-480d-40af-b908-cc5cff1b756c

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyCompact
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesIsotropicVector
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_02.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarQuotientSecond
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_74.hex_75.Thm_GlobalTheory_SplitHeckeLabel_comp_mulVec
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.LeviInv
open Matrix GlobalTheory.LeviElem
variable {R : Type} [CommRing R]
namespace GlobalTheory.ThK.LemF.LeviInv
theorem _root_.solution {n : ℕ} (s : R →+* R) (hs : ∀ z, s (s z) = z) {N g : Matrix (Fin n) (Fin n) R} {x : Fin n → R}
    (hN : N *ᵥ (s ∘ x) = x) (hg : g *ᵥ x = x) : (N * g.map s * N.map s) *ᵥ x = x := by
  have h1 : N.map s *ᵥ x = s ∘ x := by
    have := GlobalTheory.AdelicUnimod.comp_mulVec (σ := s) N (s ∘ x)
    rw [hN, show s ∘ s ∘ x = x from funext fun i => hs _] at this
    exact this.symm
  rw [← mulVec_mulVec, ← mulVec_mulVec, h1, ← GlobalTheory.AdelicUnimod.comp_mulVec, hg, hN]
end GlobalTheory.ThK.LemF.LeviInv
