-- Prove2me | Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
-- name    : Quantum_TraceInequality_CompressionInequality_SpectralBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:57:41.799948+00:00
-- url     : https://prove2.me/theorems/674bad00-e6c8-52bf-a0b1-228a7f41d61a
-- title:
--   Spectral Bounds
-- statement:
--   Definitions and structural lemmas for Spectral Bounds, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/SpectralBounds.lean

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
set_option autoImplicit true
namespace HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
section NormalCFC517
namespace ConvexityCharacterization
section SpectralBounds
variable {K : Type u}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
end SpectralBounds
end ConvexityCharacterization
end NormalCFC517
end HansenPedersen


