-- Prove2me | solution 1 for UpperTheory.V.WeylC.IsReg.diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:46:01.934099+00:00
-- url     : https://prove2.me/submissions/4be12d40-b6ff-46d2-afb9-a6eadfc26242

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
import Theorems.hex_65.hex_17.Thm_GlobalTheory_GKCoh_differentiableAt_extGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace UpperTheory.V.WeylC
namespace IsReg
theorem _root_.solution {ι κ : Type} {M : GL (Fin a) (Cinf E) → Matrix ι κ ℂ} (h : IsReg M) (i : ι) (j : κ) :
    HasFDerivAt (extGL fun y => M y i j) (fderiv ℝ (extGL fun y => M y i j) (oneL E a)) (oneL E a) :=
  (differentiableAt_extGL (h i j) (x := oneL E a) isUnit_one).hasFDerivAt
end IsReg
end UpperTheory.V.WeylC
