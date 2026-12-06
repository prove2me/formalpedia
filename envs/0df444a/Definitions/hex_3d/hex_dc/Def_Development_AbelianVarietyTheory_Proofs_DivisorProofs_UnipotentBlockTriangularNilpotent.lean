-- Prove2me | Definitions.hex_3d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBlockTriangularNilpotent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBlockTriangularNilpotent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:22:23.731085+00:00
-- url     : https://prove2.me/theorems/3ddcc319-4135-511b-b6a7-2bf7d76e0f93
-- title:
--   Unipotent Block Triangular Nilpotent
-- statement:
--   Definitions and structural lemmas for Unipotent Block Triangular Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBlockTriangularNilpotent.lean

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
namespace GlobalTheory.LeviHC.UnipFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LeviHC.UnipFrame


