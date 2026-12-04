-- Prove2me | solution 1 for GlobalTheory.RowGood.hasType_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:28:51.039199+00:00
-- url     : https://prove2.me/submissions/7dba2637-df39-419e-95d7-c96c73ea74be

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLiftAt
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_9a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorEqGoodIdempotentTypePlaces
import Theorems.hex_95.hex_dd.Thm_GlobalTheory_RowGood_hasType_flag1
import Theorems.hex_b7.hex_2f.Thm_GlobalTheory_RowGood_levelChoiceData_eq_withLevel_trivial
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.TypeRec GlobalTheory.TypeVec
attribute [local instance] GlobalTheory.TypeRec.factG Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RowGood
namespace GlobalTheory.RowGood
theorem _root_.solution {D : D7} {T : Type} (C : LevCh D T) {Sp : D.what₂.Tau → _} (θ) (M : Mult.DSModel (Yc D 0) Sp)
    (P : LevelP C.Pg D.R.r ℂ) {Tm : Mult.MMap M}
    (h : Tm ∈ Mult.Mult θ M (levS _ (C.βY 0) (C.dat0 P)) (levChi _ (C.βY 0) (C.dat0 P))) (v : M.Vec) :
    HasType (Yc D 0) (C.βY 0) (flag1L (C.dat0 C.triv)) (Tm v) := by
  rw [levelChoiceData_eq_withLevel_trivial] at h
  exact hasType_flag1 (L := C.dat0 C.triv) (P := P) fun κ hκ x => principalLevelFrame.mult_lev h v κ hκ x
end GlobalTheory.RowGood
