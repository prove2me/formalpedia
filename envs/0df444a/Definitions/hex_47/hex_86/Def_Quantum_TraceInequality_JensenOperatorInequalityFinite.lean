-- Prove2me | Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
-- name    : Quantum_TraceInequality_JensenOperatorInequalityFinite
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:54:27.3447+00:00
-- url     : https://prove2.me/theorems/47864b18-97bb-5a39-9aca-5cb9ad27a026
-- title:
--   Jensen Operator Inequality Finite
-- statement:
--   Definitions and structural lemmas for Jensen Operator Inequality Finite, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/JensenOperatorInequalityFinite.lean

import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
set_option autoImplicit true
namespace JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
noncomputable local instance _p2m_local_instance_5f7e89367f_25 : Algebra ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_5f7e89367f_26 : NormedSpace ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_5f7e89367f_27 : Module ℝ (HSum ℋ →L[ℂ] HSum ℋ) := inferInstance
noncomputable local instance _p2m_local_instance_5f7e89367f_28 : NonnegSpectrumClass ℝ (HSum ℋ →L[ℂ] HSum ℋ) :=
  inferInstance
end JensenOperatorInequality


