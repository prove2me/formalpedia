-- Prove2me | Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
-- name    : Quantum_QuantumEntropy_CFCDeriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:35:06.299847+00:00
-- url     : https://prove2.me/theorems/943b35e1-20b8-5357-8e36-00cef3eafc91
-- title:
--   CFCDeriv
-- statement:
--   Definitions and structural lemmas for CFCDeriv, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
set_option autoImplicit true
namespace CFC
open QuantumState
open scoped Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
end CFC
namespace QuantumState
universe v
variable {ℋ : Type v} [Qudit ℋ]
noncomputable def reTraceMulLeft (ρ : B ℋ) : B ℋ →ₗ[ℝ] ℝ where
  toFun X := (Tr (ρ * X).toLinearMap).re
  map_add' X Y := by
    change (Tr (ρ.toLinearMap * (X.toLinearMap + Y.toLinearMap))).re =
      (Tr (ρ.toLinearMap * X.toLinearMap)).re +
        (Tr (ρ.toLinearMap * Y.toLinearMap)).re
    rw [mul_add, map_add, Complex.add_re]
  map_smul' r X := by
    change (Tr (ρ.toLinearMap * ((r : ℂ) • X.toLinearMap))).re =
      r * (Tr (ρ.toLinearMap * X.toLinearMap)).re
    rw [mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
end QuantumState


