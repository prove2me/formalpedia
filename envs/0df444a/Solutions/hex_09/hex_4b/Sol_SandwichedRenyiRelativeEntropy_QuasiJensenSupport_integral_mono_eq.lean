-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.QuasiJensenSupport.integral_mono_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:35:36.48416+00:00
-- url     : https://prove2.me/submissions/2c6b17d9-7507-4791-911a-2fa97924d8a3

import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
open SandwichedRenyiRelativeEntropy.QuasiJensenSupport
attribute [local irreducible] sandwichedQuasi quasiVar
namespace SandwichedRenyiRelativeEntropy.QuasiJensenSupport
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : ∀ x, f x ≤ g x)
    (hg_eq : (∫ x, g x ∂μ) = c) : (∫ x, f x ∂μ) ≤ c :=
  (integral_mono hf hg hfg).trans_eq hg_eq
end SandwichedRenyiRelativeEntropy.QuasiJensenSupport
