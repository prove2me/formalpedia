-- Prove2me | solution 1 for GlobalTheory.FinPlaceDense.evFin_idemS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:25:59.908797+00:00
-- url     : https://prove2.me/submissions/8d13bb21-9db3-4197-878b-31bb3736d76a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_43.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteAdeleLocalApproximation
import Definitions.hex_39.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoUnitaryAdelicPointsAgreeOnGrowingFinset
import Definitions.hex_b0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryDenseClosureLocal
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Filter Topology GlobalTheory.AdelicLocalPoint
noncomputable section
open GlobalTheory GlobalTheory.FinPlaceDense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Classical
namespace GlobalTheory.FinPlaceDense
theorem _root_.solution (T : Finset (Pl F)) (u : Pl F) : evFin F u (idemS T) = if u ∈ T then 1 else 0 := by
  have hne : ∀ v, v ≠ u → evFin F u (GlobalTheory.LatVac.liftV v (1 : Fv F v)) = 0 := fun v hv =>
    evalV_singleFin_ne (Ne.symm hv) _
  rw [idemS, map_sum]
  split_ifs with hu
  · rw [Finset.sum_eq_single u (fun v _ hv => hne v hv) (fun h => absurd hu h), GlobalTheory.LatVac.evFin_liftV]
  · exact Finset.sum_eq_zero fun v hv => hne v (by rintro rfl; exact hu hv)
end GlobalTheory.FinPlaceDense
