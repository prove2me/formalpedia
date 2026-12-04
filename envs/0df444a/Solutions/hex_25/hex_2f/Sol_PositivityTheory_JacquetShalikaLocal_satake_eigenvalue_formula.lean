-- Prove2me | solution 1 for PositivityTheory.JacquetShalikaLocal.satake_eigenvalue_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:05:18.947854+00:00
-- url     : https://prove2.me/submissions/34fb5d44-4b9a-4a32-8bd6-c81f3d6e4e90

import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_60.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymmetricFunctionAbsoluteValues
import Definitions.hex_55.hex_0f.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundAdic
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Theorems.hex_a1.hex_68.Thm_PositivityTheory_JacquetShalikaLocal_SatakeEigenvalues_qF_eq
import Theorems.hex_49.hex_fd.Thm_PositivityTheory_JacquetShalikaLocal_SatakeEigenvalues_KGL_eq
import Theorems.hex_36.hex_c3.Thm_PositivityTheory_JacquetShalikaLocal_SatakeEigenvalues_isUnifV_uniformizer
import Theorems.hex_7d.hex_19.Thm_PositivityTheory_JacquetShalikaLocal_SatakeEigenvalues_satEig_eq
import Theorems.hex_3b.hex_5c.Thm_PositivityTheory_JacquetShalikaLocal_SatakeEigenvalues_Tj_eq
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_9d.Thm_GlobalTheory_WeylGL_Tj_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.JacquetShalikaLocal
namespace PositivityTheory.JacquetShalikaLocal
theorem _root_.solution : lift_levelP_alt₂ := by
  intro E _ _ w
  refine ⟨SatakeEigenvalues.qF_eq w, ?_⟩
  intro n V _ _ ρ v z h
  obtain ⟨-, hfix, -, hT⟩ := h
  have hK := SatakeEigenvalues.KGL_eq w n
  refine ⟨fun g hg => GlobalTheory.LGrp.mem_fixed.1 hfix g (hK ▸ hg), fun r hr => ?_⟩
  have h1 := hT _ (SatakeEigenvalues.isUnifV_uniformizer w) r hr
  rw [heckeVec, SatakeEigenvalues.Tj_eq w hr, SatakeEigenvalues.satEig_eq w hr] at h1
  rw [hK] at h1
  exact h1
end PositivityTheory.JacquetShalikaLocal
