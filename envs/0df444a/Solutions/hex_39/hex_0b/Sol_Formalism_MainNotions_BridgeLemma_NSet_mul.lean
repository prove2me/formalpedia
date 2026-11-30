-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.NSet_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:08:23.572932+00:00
-- url     : https://prove2.me/submissions/8a32cfd8-5c18-4896-a2ac-d55e8a136779

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_37.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_X_le_perp
import Theorems.hex_2d.hex_79.Thm_Formalism_MainNotions_BridgeLemma_NSet_apply_Fj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable (Fr : FrameD H r)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {g g' : V ≃ₗ[E] V} (hg : g ∈ Fr.NSet) (hg' : g' ∈ Fr.NSet) : g * g' ∈ Fr.NSet := by
  refine ⟨fun x y => ?_, fun j hj v hv => ?_, fun v hv => ?_⟩
  · show H.h (g (g' x)) (g (g' y)) = _
    rw [hg.1, hg'.1]
  · show g (g' v) - v ∈ _
    have e : g (g' v) - v = (g (g' v) - g' v) + (g' v - v) := by abel
    rw [e]
    exact Submodule.add_mem _ (hg.2.1 j hj _ (NSet_apply_Fj Fr hg' hj hv)) (hg'.2.1 j hj v hv)
  · show g (g' v) - v ∈ _
    have h1 := hg'.2.2 v hv
    have h2 : g' v ∈ H.perp (H.X Fr.f) := by
      have e : g' v = (g' v - v) + v := by abel
      rw [e]
      exact Submodule.add_mem _ (X_le_perp Fr h1) hv
    have e : g (g' v) - v = (g (g' v) - g' v) + (g' v - v) := by abel
    rw [e]
    exact Submodule.add_mem _ (hg.2.2 _ h2) h1
end Formalism.MainNotions.BridgeLemma
