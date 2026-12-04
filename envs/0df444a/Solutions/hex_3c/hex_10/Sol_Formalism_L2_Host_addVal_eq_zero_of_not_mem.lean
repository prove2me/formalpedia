-- Prove2me | solution 1 for Formalism.L2.Host.addVal_eq_zero_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:42:34.120898+00:00
-- url     : https://prove2.me/submissions/0a863e64-2672-448f-8b64-ab3c86bee603

import Definitions.hex_1f.hex_64.Def_Formalism_LocalToGlobal_UnitaryNorms_RamificationIdxEqOneOfNotDvd
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Theorems.hex_c9.hex_dc.Thm_Formalism_L2_Host_addVal_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.L2.Forms
variable {E : Type*} [Field E] [NumberField E]
namespace Formalism.L2.Host
theorem _root_.solution (ν : AddValuation E (WithTop ℤ)) (P : Ideal (𝓞 E)) (hP : P.IsMaximal)
    (hPν : ∀ y ∈ P, 0 < ν (y : E)) (s : 𝓞 E) (hs : s ∉ P) : ν (s : E) = 0 := by
  obtain ⟨a, b, hb, hab⟩ := hP.exists_inv hs
  refine le_antisymm ?_ (addVal_nonneg ν s)
  by_contra h
  push Not at h
  have h1 : 0 < ν ((a : E) * s + b) := by
    refine lt_of_lt_of_le (lt_min ?_ (hPν b hb)) (ν.map_add _ _)
    rw [ν.map_mul]
    exact lt_of_lt_of_le h (le_add_of_nonneg_left (addVal_nonneg ν a))
  have h2 : ((a : E) * s + b) = 1 := by exact_mod_cast congrArg (fun t : 𝓞 E => (t : E)) hab
  rw [h2, ν.map_one] at h1
  exact lt_irrefl _ h1
end Formalism.L2.Host
