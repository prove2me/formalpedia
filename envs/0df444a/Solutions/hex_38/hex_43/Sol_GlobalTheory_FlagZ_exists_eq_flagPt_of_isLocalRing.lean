-- Prove2me | solution 1 for GlobalTheory.FlagZ.exists_eq_flagPt_of_isLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:33:24.373507+00:00
-- url     : https://prove2.me/submissions/423ed930-0a29-4f54-8345-6741faf60099

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersionStatement
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCellStatement
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_99.hex_d1.Thm_GlobalTheory_T_flag_point_in_some_cell
import Theorems.hex_27.hex_77.Thm_GlobalTheory_T_schubert_cell_open_immersion
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ
namespace GlobalTheory.FlagZ
theorem _root_.solution (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1))
    (A : Type) [CommRing A] [IsLocalRing A] (x : Sp A ⟶ Part a l) :
    ∃ g : ι → GL (Fin N) A, x = flagPt a l g := by
  obtain ⟨w, hw⟩ := GlobalTheory.T.flag_point_in_some_cell ι κ N a l (x (IsLocalRing.closedPoint A))
  have := GlobalTheory.T.schubert_cell_open_immersion ι κ N a l w
  have hr : Set.range x ⊆ Set.range (cell a l w) := by
    rintro _ ⟨p, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint p).map x.continuous).mem_open
      (cell a l w).isOpenEmbedding.isOpen_range hw
  have e := IsOpenImmersion.lift_fac (cell a l w) x hr
  refine ⟨fun τ => GeneralLinearGroup.map (Spec.preimage (IsOpenImmersion.lift (cell a l w) x hr)).hom
    (cellGL a l w τ), ?_⟩
  rw [← spMap_flagPt]
  exact e.symm.trans (congrArg (· ≫ cell a l w) (Spec.map_preimage _).symm)
end GlobalTheory.FlagZ
