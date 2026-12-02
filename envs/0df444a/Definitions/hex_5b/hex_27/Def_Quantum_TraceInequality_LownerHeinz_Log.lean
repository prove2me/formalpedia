-- Prove2me | Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
-- name    : Quantum_TraceInequality_LownerHeinz_Log
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:40:25.940917+00:00
-- url     : https://prove2.me/theorems/5b27023c-8571-5240-80be-d39016ef33e4
-- title:
--   Log
-- statement:
--   Definitions and structural lemmas for Log, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Log.lean

import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
set_option autoImplicit true
namespace LownerHeinzCore
universe u
open CFC
section LogLimit
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
end LogLimit
end LownerHeinzCore


