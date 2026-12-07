-- Prove2me | Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlacesThetaFunctionFixedVectorShape
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlacesThetaFunctionFixedVectorShape
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:36:22.651578+00:00
-- url     : https://prove2.me/theorems/91150052-3865-5a65-91e3-7c592a97b8da
-- title:
--   Exists Places Theta Function Fixed Vector Shape
-- statement:
--   Definitions and structural lemmas for Exists Places Theta Function Fixed Vector Shape, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPlacesThetaFunctionFixedVectorShape.lean

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
import Definitions.hex_9d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiVNeOneOfTrace
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCartanInvOneOfOnb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
namespace GlobalTheory.DownLift.ShapeOff
variable {D : D7}
def offIdem (F : Type) [Field F] [NumberField F] (Sb : Finset (HeightOneSpectrum (𝓞 F))) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F :=
  1 - ∑ v ∈ Sb, singleV F v 1
def offE (D : D7) (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))) : AE D :=
  algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 (offIdem D.host.F Sb))
variable {S T : HSp D}
end GlobalTheory.DownLift.ShapeOff
end


