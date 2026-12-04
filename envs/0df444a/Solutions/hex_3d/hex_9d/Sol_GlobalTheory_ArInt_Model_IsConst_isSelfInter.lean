-- Prove2me | solution 1 for GlobalTheory.ArInt.Model.IsConst.isSelfInter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:56:05.362508+00:00
-- url     : https://prove2.me/submissions/2488f8d0-27ca-4127-b947-7b9c1b347361

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Theorems.hex_29.hex_58.Thm_GlobalTheory_ArInt_Model_IsConst_isArithHeight
import Theorems.hex_b2.hex_2d.Thm_GlobalTheory_ArInt_Model_genericPoint_asIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArithBase GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ArInt.Model
variable {L M : HermLB (𝟙 (Sp ℤ))} {s t : ℝ}
namespace GlobalTheory.ArInt.Model
namespace IsConst
theorem _root_.solution (h : IsConst L t) : L.IsSelfInter t :=
  ⟨_, h.isArithHeight, if_pos genericPoint_asIdeal⟩
end IsConst
end GlobalTheory.ArInt.Model
