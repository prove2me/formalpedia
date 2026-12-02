-- Prove2me | Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
-- name    : Quantum_TraceInequality_UnitaryBlockMatrix
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:56:26.0793+00:00
-- url     : https://prove2.me/theorems/139d2a5a-e9a8-535d-ad56-7f731774efd5
-- title:
--   Unitary Block Matrix
-- statement:
--   Definitions and structural lemmas for Unitary Block Matrix, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/UnitaryBlockMatrix.lean

import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
set_option autoImplicit true
namespace HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
section NormalCFC516
open Internal
end NormalCFC516
end HansenPedersen


