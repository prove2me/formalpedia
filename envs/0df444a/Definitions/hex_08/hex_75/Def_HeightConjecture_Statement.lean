-- Prove2me | Definitions.hex_08.hex_75.Def_HeightConjecture_Statement
-- name    : HeightConjecture_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:58:50.018484+00:00
-- url     : https://prove2.me/theorems/0875ae87-d733-50a7-9f7d-b07bb496e155
-- title:
--   Height conjecture
-- statement:
--   The conjunction of five statements about abelian varieties: a stable height bound, a stable Neron height bound, degree stability, sharpness of the slope, and existence of regular forms for all varieties. The bounds use a function built from the Ackermann function.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:303

import Mathlib
import Definitions.hex_4a.hex_47.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_AllVarietiesOccurInFamilies
import Definitions.hex_dc.hex_1a.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_StableNeronHeightWith
import Definitions.hex_49.hex_31.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_DegreeIsStable
import Definitions.hex_75.hex_e0.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_SlopeSharp
import Definitions.hex_b2.hex_0f.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_StableHeightWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture

def Statement : Prop :=
  Arithmetic.AbelianHeights.Semiabelian.StableHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
  Arithmetic.AbelianHeights.Dual.StableNeronHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
  Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ∧
  Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ∧
  Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies


