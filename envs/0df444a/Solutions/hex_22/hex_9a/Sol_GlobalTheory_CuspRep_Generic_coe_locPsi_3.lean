-- Prove2me | solution 3 for GlobalTheory.CuspRep.Generic.coe_locPsi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:09:09.658704+00:00
-- url     : https://prove2.me/submissions/19434081-86a2-49e9-817f-609f15cd55ce

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodicStatement
import Definitions.hex_44.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardAdelicAddCharStatement
import Definitions.hex_eb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformMirabolicInvariStatement
import Definitions.hex_fa.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousUnipotentColumnWhittakerTransformStatement
import Definitions.hex_01.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformColumnLawStatement
import Definitions.hex_09.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLawStatement
import Definitions.hex_17.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageUnipotentBlockColumnTransformEqZeStatement
import Definitions.hex_92.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelicStatement
import Definitions.hex_33.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMirabolicWhittakerStageOfIsCuspFormStatement
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformNeZeroStatement
import Definitions.hex_2c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitAdelicMatrixLocalComponentStatement
import Definitions.hex_b4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalUpperUnipotentAdelicUpperUnipotentStatement
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Generic
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
theorem solution (hψ : StdPsi ψ) (w : HeightOneSpectrum (𝓞 E)) (y : w.adicCompletion E) :
    (locPsi hψ w y : ℂ) = ψ (sFin E (sLoc E w y)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold sFin; try unfold sLoc; first | rfl | simp_all | ring | omega | grind | aesop)
