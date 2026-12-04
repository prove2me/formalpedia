-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.aut_inst_of_HTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:17:42.94404+00:00
-- url     : https://prove2.me/submissions/a4172629-2719-4294-8ecb-3ff6fad328d9

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Theorems.hex_8d.hex_b3.Thm_Formalism_MainNotions_S_Inh_aut_finrank_hostF
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
attribute [local instance] unitary_points_rank_zero_subsingleton
attribute [local instance] aut_compact_allPos
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7)
    (hT : aut_HTop D.sp.cm (aut_Jstd D.host.E (epsS D.R)) (aut_Lstd D.host.E D.R.r)) :
    ∃ (I : AutInst) (hn : I.n = D.R.r), I.f = D.R.f ∧ I.rd = D.host.rdE ∧
      ∀ v (i : Fin I.n), I.ε v i = epsS D.R (Fin.cast hn i) := by
  refine ⟨aut_instStd D.sp.cm (epsS D.R) hT, rfl, aut_finrank_hostF D, ?_, fun v i => rfl⟩
  have h1 : ((Module.finrank ℚ D.host.E : ℕ) : ℝ) = 2 * (Module.finrank ℚ D.host.F : ℕ) := by
    rw [D.host.der.finrank_E, D.host.der.finrank_F]
    push_cast
    ring
  unfold Formalism.BasicNotions.Host.rdE
  rw [h1]
  rfl
end Formalism.MainNotions.S.Inh
