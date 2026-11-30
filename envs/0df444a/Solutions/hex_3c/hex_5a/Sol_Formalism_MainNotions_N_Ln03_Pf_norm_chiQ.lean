-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.norm_chiQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:35:31.451283+00:00
-- url     : https://prove2.me/submissions/770d2211-f7aa-4276-aeec-7f1c878553dd

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec
import Theorems.hex_e3.hex_f5.Thm_Formalism_MainNotions_N_Ln03_Pf_norm_chiQ_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing Formalism.MainNotions.N.Ln03
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (P : LocPrime l) (g : GQ l) : ‖((P.χQ g : ℚ_[l]ˣ) : ℚ_[l])‖ = 1 := by
  have h1 := norm_chiQ_le P g
  have h2 := norm_chiQ_le P g⁻¹
  have hm : ((P.χQ g⁻¹ : ℚ_[l]ˣ) : ℚ_[l]) * ((P.χQ g : ℚ_[l]ˣ) : ℚ_[l]) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hn : ‖((P.χQ g⁻¹ : ℚ_[l]ˣ) : ℚ_[l])‖ * ‖((P.χQ g : ℚ_[l]ˣ) : ℚ_[l])‖ = 1 := by
    rw [← norm_mul, hm, norm_one]
  refine le_antisymm h1 ?_
  nlinarith [norm_nonneg ((P.χQ g⁻¹ : ℚ_[l]ˣ) : ℚ_[l]), norm_nonneg ((P.χQ g : ℚ_[l]ˣ) : ℚ_[l])]
end Formalism.MainNotions.N.Ln03.Pf
