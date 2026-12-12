-- Prove2me | solution 1 for GlobalTheory.ArchWeil.cut_eq_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:41:43.749958+00:00
-- url     : https://prove2.me/submissions/097aaa98-faa6-4d1c-a040-43d175772840

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DownRight
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_83.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorsEqAtRealPlacesSameExponents
import Theorems.hex_b7.hex_2a.Thm_GlobalTheory_ArchWeil_evI_one_sub_eInf
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchWeil
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] GlobalTheory.ArchWeil.topRingAE
namespace GlobalTheory.ArchWeil
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (m : Matrix ι ι (AE F E)) (hm : At (evI F) (m - 1)) :
    cut (eE F E) m = m := by
  have h := hm _ evI_one_sub_eInf
  have h' : (1 - eE F E) • (m - 1) = 0 := by
    rw [eE, ← map_one (algebraMap (AF F) (AE F E)), ← map_sub, algebraMap_smul]; exact h
  rw [smul_sub] at h'
  calc cut (eE F E) m = eE F E • m + (1 - eE F E) • m := by rw [cut, sub_eq_zero.mp h']
    _ = m := by rw [← add_smul, add_sub_cancel, one_smul]
end GlobalTheory.ArchWeil
