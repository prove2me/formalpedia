-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.facProd_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:51.158531+00:00
-- url     : https://prove2.me/submissions/25c2b819-b0de-4cf7-b971-50a486b6bda9

import Definitions.hex_aa.hex_68.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_VolumeAndDsigCompatOfCompatibleData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (p q : ℕ) : facProd p * facProd q ≤ facProd (p + q) := by
  unfold facProd
  rw [Finset.prod_range_add]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => by positivity)
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro j _
  exact_mod_cast Nat.factorial_le (by omega)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
