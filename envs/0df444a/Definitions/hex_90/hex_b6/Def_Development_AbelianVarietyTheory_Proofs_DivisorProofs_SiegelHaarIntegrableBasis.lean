-- Prove2me | Definitions.hex_90.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelHaarIntegrableBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelHaarIntegrableBasis
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T23:02:21.555662+00:00
-- url     : https://prove2.me/theorems/90b6cb85-a2ec-5ce2-9a40-935317c9c026
-- title:
--   Siegel Haar Integrable Basis
-- statement:
--   Definitions and structural lemmas for Siegel Haar Integrable Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelHaarIntegrableBasis.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.SiegelConv
open GlobalTheory.SiegelAvg
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
def basisLEquiv : (Fin n × Fin (Module.finrank F E) → AF F) ≃ₗ[AF F] (Fin n → AE F E) :=
  (LinearEquiv.curry (AF F) (AF F) (Fin n) (Fin (Module.finrank F E))).trans
    (LinearEquiv.piCongrRight fun _ => (Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)).equivFun.symm)
local instance topRingAEBasis : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
def basisCLEquiv : (Fin n × Fin (Module.finrank F E) → AF F) ≃L[AF F] (Fin n → AE F E) where
  toLinearEquiv := basisLEquiv F E n
  continuous_toFun := IsModuleTopology.continuous_of_linearMap (basisLEquiv F E n).toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap (basisLEquiv F E n).symm.toLinearMap
end GlobalTheory.SiegelConv


