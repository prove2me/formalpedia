-- Prove2me | solution 1 for VonNeumann.traceOutLeft_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:52:18.25045+00:00
-- url     : https://prove2.me/submissions/f0d081cc-2920-4a71-9918-99b1b64e9d3d

import Definitions.hex_94.hex_46.Def_Quantum_QuantumEntropy_VonNeumann_Basic
import Definitions.hex_6d.hex_e5.Def_Quantum_QuantumEntropy_VonNeumann_TensorLog
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor

set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
namespace VonNeumann
theorem _root_.solution (P : L ℋ₁) (Q : L ℋ₂) :
    QuantumChannel.traceOutLeft (TensorProduct.map P Q) = Tr P • Q := by
  rw [← endomorphismTensorEquiv_symm_tmul, traceOutLeft_tmul]
end VonNeumann
