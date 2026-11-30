-- Prove2me | solution 1 for Formalism.L2.G.Cmp.exists_fun_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:48:57.857414+00:00
-- url     : https://prove2.me/submissions/71950f9f-f4a0-4abe-94e4-82ddf9d6b449

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {LL Kf : Type} [Field LL] [Field Kf] (e : LL →+* Kf)
namespace Formalism.L2.G.Cmp
theorem _root_.solution {c : Kf} (hc : c ≠ 0) : ∃ π : Kf →+ LL, (∀ a x, π (e a * x) = a * π x) ∧ π c ≠ 0 := by
  letI : Module LL Kf := e.toModule
  have hne : ¬ ∀ φ : Module.Dual LL Kf, φ c = 0 := fun h => hc ((Module.forall_dual_apply_eq_zero_iff LL c).1 h)
  push_neg at hne
  obtain ⟨φ, hφ⟩ := hne
  exact ⟨φ.toAddMonoidHom, fun a x => φ.map_smul a x, hφ⟩
end Formalism.L2.G.Cmp
