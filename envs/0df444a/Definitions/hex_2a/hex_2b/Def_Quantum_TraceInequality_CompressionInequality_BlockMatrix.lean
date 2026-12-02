-- Prove2me | Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
-- name    : Quantum_TraceInequality_CompressionInequality_BlockMatrix
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:57:20.489543+00:00
-- url     : https://prove2.me/theorems/2a2bd9ec-552a-5a20-aee6-6a71868e7773
-- title:
--   Block Matrix
-- statement:
--   Definitions and structural lemmas for Block Matrix, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/BlockMatrix.lean

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
set_option autoImplicit true
namespace HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
section NormalCFC517
namespace ConvexityCharacterization
section BlockHelpers
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
noncomputable def blockCLM (a b c d : L K) :
    L (WithLp 2 (K × K)) :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ K K : WithLp 2 (K × K) ≃L[ℂ] K × K)
  let fst := (ContinuousLinearMap.fst ℂ K K : K × K →L[ℂ] K)
  let snd := (ContinuousLinearMap.snd ℂ K K : K × K →L[ℂ] K)
  let row₁ : K × K →L[ℂ] K := a.comp fst + b.comp snd
  let row₂ : K × K →L[ℂ] K := c.comp fst + d.comp snd
  e.symm.toContinuousLinearMap.comp ((row₁.prod row₂).comp e.toContinuousLinearMap)
end BlockHelpers
end ConvexityCharacterization
end NormalCFC517
end HansenPedersen


