-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.nf_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:37:07.860321+00:00
-- url     : https://prove2.me/submissions/c94c05c7-b985-42a9-90c6-acf80745aa1c

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_be.hex_f5.Thm_Formalism_MainNotions_KappaEndpoints_nf_mem_perp
import Theorems.hex_51.hex_dd.Thm_Formalism_MainNotions_KappaEndpoints_nf_fvec_mem
import Theorems.hex_ab.hex_8b.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_X_le_orth_Xplus
import Theorems.hex_9e.hex_71.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_mem_orth
import Theorems.hex_4b.hex_12.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_symm_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (F : FlagG S r T) (U I : Submodule E S.V) (hU : F.Xplus ≤ U) (hIX : I ≤ F.X)
    (hk : ∀ x ∈ F.X, (∀ w ∈ U, S.hT x w = 0) ↔ x ∈ I)
    (hs : ∀ w : S.V, (∀ a, S.hT w (F.fvec a) = 0) → ∃ x ∈ F.X, ∀ v ∈ U, S.hT (w - x) v = 0) :
    perpS S U ⊓ F.X = I ∧ perpS S U ⊔ F.X = F.XplusPerp := by
  constructor
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact (hk x h2).1 (fun w hw => p_symm_zero S (h1 w hw))
    · intro hx
      exact ⟨fun w hw => p_symm_zero S ((hk x (hIX hx)).2 hx w hw), hIX hx⟩
  · apply le_antisymm
    · refine sup_le (fun y hy x hx => hy x (hU hx)) ?_
      intro y hy x hx
      exact p_mem_orth.1 (a_X_le_orth_Xplus (⟨F, F.z⟩ : LFlag S r T) hy) x hx
    · intro w hw
      obtain ⟨x, hx, h⟩ := hs w (fun a => p_symm_zero S (hw _ (nf_fvec_mem F a)))
      have h' : w = (w - x) + x := by abel
      rw [h']
      exact Submodule.add_mem_sup (nf_mem_perp.2 (fun v hv => p_symm_zero S (h v hv))) hx
end Formalism.MainNotions.KappaEndpoints
