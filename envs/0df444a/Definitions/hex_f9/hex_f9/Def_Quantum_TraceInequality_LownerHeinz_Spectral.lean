-- Prove2me | Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
-- name    : Quantum_TraceInequality_LownerHeinz_Spectral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:40:56.484021+00:00
-- url     : https://prove2.me/theorems/f9f945d3-7d39-57fc-b8ac-ea5eb2a8e872
-- title:
--   Spectral
-- statement:
--   Definitions and structural lemmas for Spectral, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
set_option autoImplicit true
namespace LownerHeinzCore
universe u
open CFC
namespace Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
section
noncomputable local instance _p2m_local_instance_b079a0bd44_32 : PartialOrder 𝓐 := CStarAlgebra.spectralOrder 𝓐
noncomputable local instance _p2m_local_instance_b079a0bd44_33 : StarOrderedRing 𝓐 := CStarAlgebra.spectralOrderedRing 𝓐
end
end Spectral
end LownerHeinzCore


