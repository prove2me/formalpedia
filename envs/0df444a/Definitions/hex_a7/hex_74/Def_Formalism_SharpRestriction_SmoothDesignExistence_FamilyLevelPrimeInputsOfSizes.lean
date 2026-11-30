-- Prove2me | Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:21:37.939757+00:00
-- url     : https://prove2.me/theorems/a774307e-9429-5643-992e-5daf0435dfc3
-- title:
--   Family Level Prime Inputs Of Sizes
-- statement:
--   Definitions and structural lemmas for Family Level Prime Inputs Of Sizes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/FamilyLevelPrimeInputsOfSizes.lean

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
section Family
variable {eps : ℝ} (Fm : FamP eps)
structure BrT : Prop where

  t5Tw : DIV.Ev Fm fun x hx i => J.LevelPrimeColumnOtherTuples (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw

  tg : DIV.Ev Fm fun x _ i => WeightDegreeSizes.LevelPrimeNotTypePrime (Fm.D x i)
variable {Fm}
end Family
end Formalism.MainNotions.Pk
end


