-- Prove2me | solution 1 for P2M_UpperTheory_Comparison__level_gm_le_on_family_scales_fe251d958d16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:29.151132+00:00
-- url     : https://prove2.me/submissions/b708c218-9920-49a0-a56b-473e1ad64fec

import Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
import Definitions.hex_f2.hex_51.Def_Formalism_SharpRestriction_GlobalSchurBounds_TieGlobal
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c4.hex_fc.Def_Development_AutomorphicArithmetic_PrimitiveCosets_LevelGmLeOnFamilyScales
import Theorems.hex_5f.hex_f0.Thm_P2M_UpperTheory_Comparison__tiedCore_of_chainTied_b3b5b3efe7a0
import Theorems.hex_ea.hex_6e.Thm_P2M_UpperTheory_Comparison__windowInequality_of_artinInputs_6b3c924687e5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Comparison₂
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions
namespace UpperTheory.Comparison₂
theorem _root_.solution (Λ : Level) :
    ChebyshevInequalityOnWindows (Fam := FamP) (fun Fm => Fm.toFamCore) (fun Fm => ChainTied Fm) Λ :=
  windowInequality_of_artinInputs (fun Fm => tiedCore_of_chainTied Fm) Λ
end UpperTheory.Comparison₂
