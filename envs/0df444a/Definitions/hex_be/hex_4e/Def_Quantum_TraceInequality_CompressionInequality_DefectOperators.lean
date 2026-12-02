-- Prove2me | Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
-- name    : Quantum_TraceInequality_CompressionInequality_DefectOperators
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:58:22.988824+00:00
-- url     : https://prove2.me/theorems/be4e5fea-68ef-5a20-8c6d-1d66dd998c12
-- title:
--   Defect Operators
-- statement:
--   Definitions and structural lemmas for Defect Operators, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/DefectOperators.lean

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
set_option autoImplicit true
namespace HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
section NormalCFC517
namespace ConvexityCharacterization
open scoped ComplexOrder
section DefectOperators
noncomputable def defectRight {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    (C : L K) : L K :=
  cfcR (ℋ := K) (fun t : ℝ ↦ Real.sqrt (1 - t)) (star C * C)
noncomputable def defectLeft {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    (C : L K) : L K :=
  cfcR (ℋ := K) (fun t : ℝ ↦ Real.sqrt (1 - t)) (C * star C)
end DefectOperators
end ConvexityCharacterization
end NormalCFC517
end HansenPedersen


