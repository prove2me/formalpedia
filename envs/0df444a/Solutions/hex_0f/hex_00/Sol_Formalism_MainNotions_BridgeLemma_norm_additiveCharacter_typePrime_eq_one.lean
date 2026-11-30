-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.norm_additiveCharacter_typePrime_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:30:43.78878+00:00
-- url     : https://prove2.me/submissions/c2a82e27-e08b-4bd4-829f-9ee56f68f51d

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
import Theorems.hex_9f.hex_84.Thm_Formalism_MainNotions_BridgeLemma_psi_eq_psi_zero_of_not_split
import Theorems.hex_c0.hex_46.Thm_Formalism_MainNotions_LocalModelPeriodLattices_R_top
import Theorems.hex_5a.hex_ec.Thm_Formalism_MainNotions_LocalModelPeriodLattices_unitary_of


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
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel ComplexConjugate
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hOK : M.OK) (hs : M.split = none) (x : E) : ‖M.L.psi0 x‖ = 1 := by
  have h := Formalism.MainNotions.LocalModelPeriodLattices.unitary_of M hOK (Formalism.MainNotions.LocalModelPeriodLattices.R_top M hOK).1 (Formalism.MainNotions.LocalModelPeriodLattices.R_top M hOK).2.1
    (Formalism.MainNotions.LocalModelPeriodLattices.R_top M hOK).2.2 x
  rw [psi_eq_psi_zero_of_not_split hs] at h
  have h1 : M.L.psi0 x * M.L.psi0 (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [← h, Complex.mul_conj] at h1
  have h2 : Complex.normSq (M.L.psi0 x) = 1 := by exact_mod_cast h1
  rw [Complex.normSq_eq_norm_sq] at h2
  have h3 : 0 ≤ ‖M.L.psi0 x‖ := norm_nonneg _
  nlinarith
end Formalism.MainNotions.BridgeLemma
