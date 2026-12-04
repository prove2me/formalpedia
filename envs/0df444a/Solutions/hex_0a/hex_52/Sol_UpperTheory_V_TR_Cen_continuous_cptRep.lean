-- Prove2me | solution 1 for UpperTheory.V.TR.Cen.continuous_cptRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:33:56.405488+00:00
-- url     : https://prove2.me/submissions/3955d154-9ac6-455e-97ce-c40d6b0a7b6b

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_59.hex_d2.Thm_UpperTheory_V_TR_val_mem_invSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host
open GlobalTheory.CuspRep (Af GA finGL)
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.Cen
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
namespace UpperTheory.V.TR.Cen
theorem _root_.solution (φ : Sm E a) (g : GA E a) : Continuous fun k : Kinf E a => (cptRep E a k φ).1 g := by
  have e : (fun k : Kinf E a => (cptRep E a k φ).1 g) =
      fun k => chart φ.1 g (toL (Unitary.toUnits k : GL (Fin a) (Rinf E)).val) := by
    funext k
    rw [chart_val]
    rfl
  rw [e]
  have h3 : Continuous fun k : Kinf E a =>
      toL ((Unitary.toUnits k : GL (Fin a) (Rinf E)) : Matrix (Fin a) (Fin a) (Rinf E)) := continuous_subtype_val
  exact (φ.2 g).continuousOn.comp_continuous h3 fun k => val_mem_invSet _
end UpperTheory.V.TR.Cen
