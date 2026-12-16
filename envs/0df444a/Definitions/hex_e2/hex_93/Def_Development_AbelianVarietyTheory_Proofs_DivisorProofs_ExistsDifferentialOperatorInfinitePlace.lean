-- Prove2me | Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDifferentialOperatorInfinitePlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDifferentialOperatorInfinitePlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:08:59.968264+00:00
-- url     : https://prove2.me/theorems/e293c18e-a8ee-59c8-88fc-b717749246ad
-- title:
--   Exists Differential Operator Infinite Place
-- statement:
--   Definitions and structural lemmas for Exists Differential Operator Infinite Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDifferentialOperatorInfinitePlace.lean

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_8a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLaplacianPolData
import Definitions.hex_47.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMultLiftDividedPowers
import Definitions.hex_77.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAlongRealLineBound
import Definitions.hex_00.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitianStatement
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
namespace GlobalTheory.ThKSmoothDerSmall
open Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.RealLift GlobalTheory.RealLift.Main GlobalTheory.ThKFockDer
open scoped Classical
end GlobalTheory.ThKSmoothDerSmall


