-- Prove2me | Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
-- name    : Quantum_TraceInequality_LownerHeinz_RpowZeroOne
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:39:25.869182+00:00
-- url     : https://prove2.me/theorems/3f983f59-2f0c-5ae1-b936-45bc151f9118
-- title:
--   Rpow Zero One
-- statement:
--   Definitions and structural lemmas for Rpow Zero One, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/RpowZeroOne.lean

import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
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


