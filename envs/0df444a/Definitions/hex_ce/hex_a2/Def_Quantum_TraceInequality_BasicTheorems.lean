-- Prove2me | Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
-- name    : Quantum_TraceInequality_BasicTheorems
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:54:00.906568+00:00
-- url     : https://prove2.me/theorems/cea24d22-ea0e-5156-8275-f84bdfef36e3
-- title:
--   Basic Theorems
-- statement:
--   Definitions and structural lemmas for Basic Theorems, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BasicTheorems.lean

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
set_option autoImplicit true
namespace HansenPedersen
universe u
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
namespace Internal
instance instIsScalarTowerRealComplexL :
    IsScalarTower ℝ ℂ (L ℋ) := RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
end Internal
end HansenPedersen


