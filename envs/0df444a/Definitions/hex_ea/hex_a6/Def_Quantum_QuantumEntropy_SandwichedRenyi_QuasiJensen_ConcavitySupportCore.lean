-- Prove2me | Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
-- name    : Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T02:35:09.055522+00:00
-- url     : https://prove2.me/theorems/eaa635b2-3544-5bed-8163-9ff66e61928c
-- title:
--   Concavity Support Core
-- statement:
--   Definitions and structural lemmas for Concavity Support Core, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean

import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
set_option autoImplicit true
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
section RepresentationSupport
variable {ℋ : Type u} [Qudit ℋ]
end RepresentationSupport
namespace QuasiJensenSupport
section JointlyConvexNonneg
attribute [local irreducible] quasiVar
end JointlyConvexNonneg
section JointlyConcaveNonneg
attribute [local irreducible] sandwichedQuasi
end JointlyConcaveNonneg
attribute [local irreducible] sandwichedQuasi quasiVar
noncomputable def concavityUnitaryEquiv {ℋ : Type u} [Qudit ℋ] :
    unitary (L ℋ) ≃⋆* unitary (B ℋ) := by
  let e : L ℋ ≃⋆ₐ[ℂ] B ℋ :=
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      map_star' := fun A => by
        rw [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
        exact LinearMap.adjoint_toContinuousLinearMap A }
  let es : L ℋ ≃⋆* B ℋ := { e.toStarRingEquiv with }
  exact Unitary.mapEquiv es
noncomputable def concavityRightTwirlCLM
    {𝒦 ℋ_env : Type u} [Qudit 𝒦] [Qudit ℋ_env]
    (X : B (𝒦 ⊗[ℂ] ℋ_env))
    (u : unitary (B ℋ_env)) :
    B (𝒦 ⊗[ℂ] ℋ_env) :=
  HaarUnitaryCLM.tensorMap (1 : B 𝒦) (u : B ℋ_env) * X *
    HaarUnitaryCLM.tensorMap (1 : B 𝒦) (star (u : B ℋ_env))
section JensenHaarCore
end JensenHaarCore
end QuasiJensenSupport
end SandwichedRenyiRelativeEntropy


