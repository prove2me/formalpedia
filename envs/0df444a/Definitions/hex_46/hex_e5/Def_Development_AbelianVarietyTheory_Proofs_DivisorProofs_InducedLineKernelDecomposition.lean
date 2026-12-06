-- Prove2me | Definitions.hex_46.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLineKernelDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLineKernelDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:12:10.087459+00:00
-- url     : https://prove2.me/theorems/46e5af3c-197b-5273-a42c-a7d7bc014e96
-- title:
--   Induced Line Kernel Decomposition
-- statement:
--   Definitions and structural lemmas for Induced Line Kernel Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedLineKernelDecomposition.lean

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_5a.hex_91.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LineCellScalars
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
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
namespace GlobalTheory.JacLineSplit.Eigen
open GlobalTheory.LeviBlockExponentLocal GlobalTheory.SplitWeil
section Lemmas
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Lemmas
section Main
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def rowOf (a a' : ℕ)
    (b : SizeMatrix (fun j : Fin 2 => Fin (![a, a'] j)) (fun j : Fin 3 => Fin (tripSizes 1 (a + a' - 2) (a + a') j)))
    (j : Fin 3) : Fin 2 := if b.1 0 j = 1 then 0 else 1
end Main
section Geo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Geo
end GlobalTheory.JacLineSplit.Eigen
end


