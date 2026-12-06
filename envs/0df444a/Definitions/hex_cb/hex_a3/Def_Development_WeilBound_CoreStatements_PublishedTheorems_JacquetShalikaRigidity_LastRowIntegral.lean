-- Prove2me | Definitions.hex_cb.hex_a3.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LastRowIntegral
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LastRowIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:48:06.388145+00:00
-- url     : https://prove2.me/theorems/cba3931d-826f-5e7f-86e4-7c116730248c
-- title:
--   Last Row Integral
-- statement:
--   Definitions and structural lemmas for Last Row Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LastRowIntegral.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.AdelicQuotientData
namespace LastRowIntegral
open ValuativeRel
variable {E : Type} [Field E] [NumberField E]
end LastRowIntegral
namespace LastRowIntegral
open ValuativeRel GroundTheory.Automorphic.Iwasawa
end LastRowIntegral
end PositivityTheory.AdelicQuotientData
end


