-- Prove2me | Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
-- name    : Quantum_QuantumMechanics_BridgeCertificates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:34:27.172986+00:00
-- url     : https://prove2.me/theorems/e54e23f2-c48d-5286-87d6-221940c50c98
-- title:
--   Bridge Certificates
-- statement:
--   Definitions and structural lemmas for Bridge Certificates, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/BridgeCertificates.lean

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
set_option autoImplicit true
namespace GeneralizedPerspectiveFunction
open LownerHeinzTheorem
universe u
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
end GeneralizedPerspectiveFunction
namespace GeneralizedPerspectiveFunction
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
end
end GeneralizedPerspectiveFunction


