-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Nb.DistLift.val_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T18:48:22.026956+00:00
-- url     : https://prove2.me/submissions/5bf13ad0-a05d-479e-af70-ddaee98e0994

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_57.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KmapComp
import Definitions.hex_c8.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_SCls
import Definitions.hex_67.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_XiDist
import Theorems.hex_51.hex_cd.Thm_UpperTheory_V_Z_Kato_Nb_DistLift_hv
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_ac.hex_3f.Thm_PI_LocalEndW_val_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Nb
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb UpperTheory.V.Z.Kato.Nb.DistLift
variable {l N M₀ : ℕ} [NeZero l] [NeZero N] [NeZero M₀] [NeZero (l * M₀)] [NeZero (N * M₀)] [NeZero (N * (l * M₀))]
namespace UpperTheory.V.Z.Kato.Nb.DistLift
theorem _root_.solution (h : N * M₀ ∣ N * (l * M₀)) (s' : ZMod (N * (l * M₀))) :
    (ZMod.castHom h (ZMod (N * M₀)) s').val = s'.val % (N * M₀) := by
  rw [← hv, ZMod.val_natCast]
end UpperTheory.V.Z.Kato.Nb.DistLift
