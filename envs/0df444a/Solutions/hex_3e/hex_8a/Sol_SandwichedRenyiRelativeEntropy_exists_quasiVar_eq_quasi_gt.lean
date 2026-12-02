-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.exists_quasiVar_eq_quasi_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:28:25.940738+00:00
-- url     : https://prove2.me/submissions/6de509ec-2a73-4c1a-bafe-6acb8b656f02

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Theorems.hex_12.hex_5c.Thm_SandwichedRenyiRelativeEntropy_quasiVarOpt_eq_direct
import Theorems.hex_96.hex_f8.Thm_SandwichedRenyiRelativeEntropy_quasiVarOpt_eq_quasi_gt
import Theorems.hex_80.hex_54.Thm_QuantumChannel_isPositive_conj

section
open QuantumState
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
section Definition
open LiebAndoTrace GeneralizedPerspectiveFunction
universe uDef
variable {ℋ : Type uDef} [Qudit ℋ]
variable [Nontrivial ℋ]
end Definition
section VariationalRepresentation
universe u
variable {ℋ : Type u} [Qudit ℋ]
private lemma quasiVarOpt_isPositive {α : ℝ} {ρ σ : L ℋ} :
    (quasiVarOpt α ρ σ).IsPositive := by
  rw [quasiVarOpt_eq_direct]
  let P := CFC.rpow σ ((1 - α) / (2 * α))
  let X := P * ρ * P
  change (P * CFC.rpow X (α - 1) * P).IsPositive
  have hP_sa : IsSelfAdjoint P := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hXpow_pos : (CFC.rpow X (α - 1)).IsPositive :=
    (LinearMap.nonneg_iff_isPositive _).1 CFC.rpow_nonneg
  exact QuantumChannel.isPositive_conj hP_sa hXpow_pos
end VariationalRepresentation
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {α : ℝ} (hα : 1 < α) {ρ σ : L ℋ}
    (hρ : ρ.IsPositive) (hσ : σ.IsPositive)
    (hσ_unit : IsUnit σ) :
    ∃ H : L ℋ, H.IsPositive ∧ quasiVar α ρ σ H = sandwichedQuasi α ρ σ :=
  ⟨quasiVarOpt α ρ σ, quasiVarOpt_isPositive,
    quasiVarOpt_eq_quasi_gt hα hρ hσ hσ_unit⟩
end SandwichedRenyiRelativeEntropy
