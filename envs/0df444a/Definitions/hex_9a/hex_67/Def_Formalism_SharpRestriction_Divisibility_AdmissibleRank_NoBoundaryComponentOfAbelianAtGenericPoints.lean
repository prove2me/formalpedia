-- Prove2me | Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
-- name    : Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:14:56.474052+00:00
-- url     : https://prove2.me/theorems/9a677f5c-5d41-52da-9b04-87935e69aa5f
-- title:
--   No Boundary Component Of Abelian At Generic Points
-- statement:
--   Definitions and structural lemmas for No Boundary Component Of Abelian At Generic Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NoBoundaryComponentOfAbelianAtGenericPoints.lean

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
section WeightAlgebra
variable {D : D7}
end WeightAlgebra
section P08F
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (PL : Formalism.MainNotions.DIV.Align.PrinLevF Fm) (BF : WeightFamilies.ProvF Fm)
  (PF : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), ModuliIntegralCharts.Prov (Fm.D x i))
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), WeightAlgebra.Prov (Fm.D x i) (BF x hx i) (PF x hx i))
end P08F
section BoundaryLocalData
variable (D : D7) (X : ModuliIntegralCharts.Prov D)
end BoundaryLocalData
section IntegralModelsLocalData
variable (D : D7) (XD : DivX D) (X : IntegralModelsLocalData.Prov D XD)
end IntegralModelsLocalData
section WeightThresholdDefs
variable (D : D7) (V : DivX D) (P : Formalism.MainNotions.DIV.Align.PrinLev V) (X : IntegralModelsLocalData.Prov D V)
end WeightThresholdDefs
section WeightThresholdDefs
variable (D : D7) (V : DivX D) (P : Formalism.MainNotions.DIV.Align.PrinLev V) (X : IntegralModelsLocalData.Prov D V)
end WeightThresholdDefs
section WeightThresholdDefs
variable (D : D7) (V : DivX D) (P : Formalism.MainNotions.DIV.Align.PrinLev V) (X : IntegralModelsLocalData.Prov D V)
end WeightThresholdDefs
section Fam66x
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (PL : Formalism.MainNotions.DIV.Align.PrinLevF Fm) (XF : IntegralModelsLocalData.ProvF Fm)
end Fam66x
section Base
variable {D : D7}
noncomputable def zText (L : SizeData₂ D) : ℝ := (D.R.f : ℝ) * (D.R.r : ℝ) + L.sc.L + logdE D
end Base
end Formalism.MainNotions.DIV


