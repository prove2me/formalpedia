-- Prove2me | Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:46:03.984834+00:00
-- url     : https://prove2.me/theorems/55b29c0a-3cf1-5e35-b946-785962f2ef5e
-- title:
--   Exists Nonvanishing Finite Datum Definite Lift
-- statement:
--   Definitions and structural lemmas for Exists Nonvanishing Finite Datum Definite Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNonvanishingFiniteDatumDefiniteLift.lean

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.AdjDatumNe
open GlobalTheory.AdelicLatMove GlobalTheory.PlaceVec
def rectOne (R : Type) [Zero R] [One R] (b a : ℕ) : Matrix (Fin b) (Fin a) R :=
  fun i j => if i.val = j.val then 1 else 0
variable {D : D7}
end GlobalTheory.AdjDatumNe
end


