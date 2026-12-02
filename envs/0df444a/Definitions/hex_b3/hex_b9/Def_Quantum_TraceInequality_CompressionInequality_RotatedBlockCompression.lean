-- Prove2me | Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
-- name    : Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:57:59.764743+00:00
-- url     : https://prove2.me/theorems/b3b932af-f850-57d8-b529-1976d1a37cce
-- title:
--   Rotated Block Compression
-- statement:
--   Definitions and structural lemmas for Rotated Block Compression, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/RotatedBlockCompression.lean

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Mathlib.Algebra.Star.UnitaryStarAlgAut
set_option autoImplicit true
namespace HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
section NormalCFC517
namespace ConvexityCharacterization
section RotatedBlockCompression
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
noncomputable def unitaryConjStarAlgHom (U : unitary (L K)) : L K →⋆ₐ[ℂ] L K :=
  StarAlgHomClass.toStarAlgHom (Unitary.conjStarAlgAut ℂ (L K) (star U))
end RotatedBlockCompression
end ConvexityCharacterization
end NormalCFC517
end HansenPedersen


