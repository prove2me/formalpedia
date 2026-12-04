-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.aut_exists_lowUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:22:28.099565+00:00
-- url     : https://prove2.me/submissions/4bb50d81-d624-4987-a394-4a5f0fc10fe4

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton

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
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : IsDS ε lam σ) :
    ∃ w : H, IsLowUnit ε lam σ w := by
  obtain ⟨_, _, _, _, _, ⟨S, hS⟩, _⟩ := h
  obtain ⟨_, _, _, ⟨v, hvS, hv0, _⟩, _⟩ := id hS
  refine ⟨((‖v‖ : ℂ))⁻¹ • v, ?_⟩
  unfold IsLowUnit lowKSub
  have hS' : S ∈ {S' : Submodule ℂ H | IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S'} := hS
  exact ⟨norm_smul_inv_norm hv0, le_sSup hS' (S.smul_mem _ hvS)⟩
end Formalism.MainNotions.S.Inh
