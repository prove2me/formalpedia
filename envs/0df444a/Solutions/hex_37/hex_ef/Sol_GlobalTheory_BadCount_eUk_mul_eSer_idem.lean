-- Prove2me | solution 1 for GlobalTheory.BadCount.eUk_mul_eSer_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:51.749802+00:00
-- url     : https://prove2.me/submissions/0446066b-532a-4907-85e6-101a90798854

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
import Theorems.hex_2d.hex_13.Thm_GlobalTheory_RowLev_LevelIdem_eUk_eJk_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount
open Polynomial
variable (D : D7)
namespace GlobalTheory.BadCount
theorem _root_.solution (k : Fin 2) (ψ₀ : AddChar (ZMod (D.host.g k)) ℂ) (f : (ZMod (D.host.g k))[X]) :
    (eUk D k ψ₀ * D.ntypes.eSer k f) * (eUk D k ψ₀ * D.ntypes.eSer k f) = eUk D k ψ₀ * D.ntypes.eSer k f := by
  have ha := (GlobalTheory.RowLev.LevelIdem.eUk_eJk_spec D k ψ₀ _ (Or.inl rfl)).1
  rw [mul_assoc, D.ntypes.eSer_central k f (eUk D k ψ₀ * D.ntypes.eSer k f), mul_assoc, D.ntypes.eSer_idem,
    ← mul_assoc, ha]
end GlobalTheory.BadCount
