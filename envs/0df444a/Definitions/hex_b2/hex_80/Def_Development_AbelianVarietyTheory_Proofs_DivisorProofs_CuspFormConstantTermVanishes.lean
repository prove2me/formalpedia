-- Prove2me | Definitions.hex_b2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:48:48.403326+00:00
-- url     : https://prove2.me/theorems/b2804f57-05e2-52cb-95aa-22c738c30240
-- title:
--   Cusp Form Constant Term Vanishes
-- statement:
--   Definitions and structural lemmas for Cusp Form Constant Term Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormConstantTermVanishes.lean

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_9b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToIdeleESymm
import Definitions.hex_ad.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSplitTorusSectionStatement
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementUniqueStatement
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMulStatement
import Definitions.hex_3d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolicStatement
import Definitions.hex_5c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPointsStatement
import Definitions.hex_cc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElementStatement
import Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegmentStatement
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingleStatement
import Definitions.hex_a9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicFrameTorusElementMatrixEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.PositionPeel
open Matrix GlobalTheory.StdPar GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE conjUnit)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
end GlobalTheory.PositionPeel
namespace GlobalTheory.PositionPeel
open GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
end GlobalTheory.PositionPeel
end


