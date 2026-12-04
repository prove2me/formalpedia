-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.aut_rowsTie_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:39:36.393377+00:00
-- url     : https://prove2.me/submissions/3a819369-df04-4252-a685-c25f910c54dd

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Theorems.hex_3c.hex_e5.Thm_Formalism_MainNotions_S_Inh_aut_isHCParam_of_autTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open MeasureTheory NumberField Matrix Finset IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S
open scoped TensorProduct InnerProductSpace ComplexOrder
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (X : RowsAut) :
    Formalism.MainNotions.PlaceDegreeData.RowsTie D X ↔ (∃ pl : InfinitePlace X.I.F ≃ D.what₂.Tau, AutTie D X pl) ∧
      (SplitsCompl D.host.E (D.host.g 0) → SplitsCompl X.I.E X.g₀) := by
  unfold Formalism.MainNotions.PlaceDegreeData.RowsTie
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨⟨pl, T⟩, h3⟩
    exact ⟨⟨pl, T⟩, fun v => aut_isHCParam_of_autTie T v, h3⟩
end Formalism.MainNotions.S.Inh
