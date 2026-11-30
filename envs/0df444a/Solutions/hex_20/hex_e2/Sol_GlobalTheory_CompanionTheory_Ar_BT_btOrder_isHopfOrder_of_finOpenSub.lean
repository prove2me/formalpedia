-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.btOrder_isHopfOrder_of_finOpenSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:42:39.936621+00:00
-- url     : https://prove2.me/submissions/97788fb2-67f9-43e6-85df-1a977c98b38c

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_7d.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderInductionInjectiveStatement
import Definitions.hex_8b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemBtOrderIffBtSetStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_21.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrderStatement
import Definitions.hex_bc.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrder
import Theorems.hex_73.hex_2c.Thm_GlobalTheory_T_finite_open_hopf_order
import Theorems.hex_1d.hex_b0.Thm_GlobalTheory_T_hopf_order_induction_injective
import Theorems.hex_fc.hex_01.Thm_GlobalTheory_T_mem_btOrder_iff_btSet
import Theorems.hex_36.hex_b9.Thm_GlobalTheory_T_regular_function_iff_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
namespace GlobalTheory.CompanionTheory.Ar.BT
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U : Γ.G.left.Opens), Γ.IsFinOpenSub U → IsHopfOrder (Γ.btOrder U) := by
  intro R _ _ _ T _ _ Γ U hU
  obtain ⟨H, A, hH, hA, hAf⟩ := GlobalTheory.T.finite_open_hopf_order R T Γ U hU
  have key : Γ.btOrder U = indOrder H.subtype A := by
    ext f
    rw [GlobalTheory.T.mem_btOrder_iff_btSet R T Γ U f]
    constructor
    · intro hf t
      obtain ⟨s, hs⟩ := (GlobalTheory.T.regular_function_iff_section R T Γ U _).1 (hf t)
      exact (hAf _).2 ⟨s, fun t' h => hs t' h⟩
    · intro hf t
      refine (GlobalTheory.T.regular_function_iff_section R T Γ U _).2 ?_
      obtain ⟨s, hs⟩ := (hAf _).1 (hf t)
      exact ⟨s, fun t' h => hs ⟨t', (hH t').2 h⟩ h⟩
  rw [key]
  exact GlobalTheory.T.hopf_order_induction_injective R T H H.subtype H.subtype_injective A hA
end GlobalTheory.CompanionTheory.Ar.BT
