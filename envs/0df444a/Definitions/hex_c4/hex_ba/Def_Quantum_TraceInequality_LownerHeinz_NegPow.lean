-- Prove2me | Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
-- name    : Quantum_TraceInequality_LownerHeinz_NegPow
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:40:03.376167+00:00
-- url     : https://prove2.me/theorems/c4ba8bcc-1c53-54bc-904c-2192ec0d622e
-- title:
--   Neg Pow
-- statement:
--   Definitions and structural lemmas for Neg Pow, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/NegPow.lean

import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
set_option autoImplicit true
namespace LownerHeinzCore
universe u
open CFC
section Spectrum
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
end Spectrum
end LownerHeinzCore


