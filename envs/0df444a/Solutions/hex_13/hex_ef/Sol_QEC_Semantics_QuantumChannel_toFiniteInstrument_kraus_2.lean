-- Prove2me | solution 2 for QEC.Semantics.QuantumChannel.toFiniteInstrument_kraus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:49:50.157293+00:00
-- url     : https://prove2.me/submissions/626eab8d-91d4-4311-851e-fc5f30c7f087

import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_cb.hex_a2.Def_QEC_Semantics_Instruments_Sequential_DependentComposition
import Definitions.hex_19.hex_3b.Def_QEC_Semantics_Channels_Instrument

set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
open QEC.Semantics.QuantumChannel
variable {H K : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
namespace QEC.Semantics.QuantumChannel
theorem _root_.solution (Φ : QuantumChannel H K) :
    (Φ.toFiniteInstrument).kraus = Φ.chosenKrausFamily :=
  rfl
end QEC.Semantics.QuantumChannel
