-- Prove2me | Definitions.hex_1b.hex_64.Def_Quantum_TraceInequality_LiebAndo_TraceMapLM
-- name    : Quantum_TraceInequality_LiebAndo_TraceMapLM
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:34:40.775074+00:00
-- url     : https://prove2.me/theorems/1b646d43-5148-5bf1-8bba-7d770dff5edd
-- title:
--   Trace Map LM
-- statement:
--   Definitions and structural lemmas for Trace Map LM, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/TraceMapLM.lean

import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
set_option autoImplicit true
open QuantumState
namespace LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
noncomputable def liebTraceMap (s : ℝ) (K A B : L ℋ) : ℝ :=
  (Tr (A ^ s * star K * B ^ (1 - s) * K)).re
noncomputable def andoTraceMap (q r : ℝ) (K A B : L ℋ) : ℝ :=
  (Tr (A ^ q * star K * B ^ (-r) * K)).re
end LiebAndoTrace


