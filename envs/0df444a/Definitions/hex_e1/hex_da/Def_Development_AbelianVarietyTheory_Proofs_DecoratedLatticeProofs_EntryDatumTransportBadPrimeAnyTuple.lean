-- Prove2me | Definitions.hex_e1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EntryDatumTransportBadPrimeAnyTuple
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EntryDatumTransportBadPrimeAnyTuple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:52:21.249825+00:00
-- url     : https://prove2.me/theorems/e1da71c1-a262-5e3b-a76a-b16f2e43d161
-- title:
--   Entry Datum Transport Bad Prime Any Tuple
-- statement:
--   Definitions and structural lemmas for Entry Datum Transport Bad Prime Any Tuple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EntryDatumTransportBadPrimeAnyTuple.lean

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_27.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInvOfNear
import Definitions.hex_91.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPrimeCongruentMapsFrameReadingsBound
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Ker
namespace GlobalTheory.Transport.EntryAny
open GlobalTheory.Transport.Entry
end GlobalTheory.Transport.EntryAny


