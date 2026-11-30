-- Prove2me | Definitions.hex_0d.hex_3a.Def_Formalism_SharpRestriction_SmoothDesignExistence_PlaceDegreeData
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_PlaceDegreeData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:45:21.10177+00:00
-- url     : https://prove2.me/theorems/0d3af3eb-a77e-47a7-82aa-cf3c249604b9
-- title:
--   Place Degree Data
-- statement:
--   Definitions and structural lemmas for Place Degree Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/PlaceDegreeData.lean

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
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
open Formalism.BasicNotions
structure CountingHypotheses : Prop where

  p30 : PlaceDegreeData.UniformExportStatement
  admOne : ∀ D : D7, PlaceDegreeData.adm1 D
  local_admissible_second : ∀ D : D7, PlaceDegreeData.adm2 D
  local_admissible_third : ∀ D : D7, PlaceDegreeData.adm3 D
  siegelMassRatioAlt : Formalism.HermitianLatticesTheory.SiegelMassRatio
  admFive : ∀ D : D7, PlaceDegreeData.adm5 D
  local_admissible_sixth : ∀ D : D7, PlaceDegreeData.adm6 D
  residueConstantBound : ∃ Cres : ℝ, ∀ D : D7, PlaceDegreeData.adm7 D Cres
  admEight : ∀ D : D7, PlaceDegreeData.adm8 D
end Formalism.MainNotions.Pk
end


