-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaUnipotent.norm_ns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:31:16.939092+00:00
-- url     : https://prove2.me/submissions/0bf784fa-74b8-4c4b-b9fe-3755f96c0dae

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_e4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerUnipotentCharacter
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaUnipotentInvariance
import Theorems.hex_cb.hex_85.Thm_GlobalTheory_CompanionTheory_ThetaUnipotent_algebraMap_rat_eq
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_ee.hex_61.Thm_GroundTheory_Global_InfinitePlace_algebraMap_norm_eq_prod
import Theorems.hex_b7.hex_4e.Thm_GroundTheory_Global_SemiLocal_algebraMap_norm_eq_prod
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_e4.hex_ff.Thm_GroundTheory_LocalField_algebraMap_norm_eq_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv pri dia2 pt)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUnipotent
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.ThetaUnipotent
theorem _root_.solution (v : Pl) (w : PlK K) [i : w.asIdeal.LiesOver v.asIdeal]
    (hu : ∀ w' : PlK K, w'.asIdeal.LiesOver v.asIdeal → w' = w) (ξ : K) :
    Algebra.norm (Qv v) (algebraMap K (Kv K w) ξ) = algebraMap ℚ (Qv v) (Algebra.norm ℚ ξ) := by
  classical
  have h := SemiLocal.algebraMap_norm_eq_prod (K := ℚ) (L := K) v ξ
  haveI : Subsingleton (SemiLocal.PlacesOver K v) :=
    ⟨fun a b => Subtype.ext ((hu a.1 a.2).trans (hu b.1 b.2).symm)⟩
  rw [Fintype.prod_subsingleton _ (⟨w, i⟩ : SemiLocal.PlacesOver K v)] at h
  refine h.symm.trans ?_
  rw [algebraMap_rat_eq, algebraMap_rat_eq]
end GlobalTheory.CompanionTheory.ThetaUnipotent
