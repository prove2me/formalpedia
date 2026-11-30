-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.Pack.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:58:06.276197+00:00
-- url     : https://prove2.me/submissions/1b47edd5-572f-4f9e-ae79-75ad6af9c642

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_f1.hex_73.Thm_Formalism_MainNotions_LatticeVariant_nval_nonneg
import Theorems.hex_94.hex_17.Thm_Formalism_MainNotions_LatticeVariant_Pack_det_unit
import Theorems.hex_db.hex_60.Thm_Formalism_MainNotions_LatticeVariant_Pack_exists_basis
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_11.hex_1d.Thm_Formalism_MainNotions_LatticeVariant_Pack_v_eq
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_f0.hex_c4.Thm_Formalism_IrreducibleCountingLemmas_TW_Idx_exists_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
namespace Formalism.MainNotions.LatticeVariant
namespace Pack
theorem _root_.solution [CharZero (FractionRing (X.O i))] (hF : FrobEx N) (h12 : AugmentationCompatibility Y) (h13 : HeckeOperatorsCommute Y)
    (hi : X.NonzeroIndexPlace i) (hj : j ∈ Finset.Icc 1 D.R.m) :
    p.Main := by
  obtain ⟨n, β, ⟨es⟩⟩ := p.exists_basis
  refine ⟨p.f β es, ?_, fun A0 hA0 => p.good β es hF h12 hi hj (fun P0 hP0 hu => p.det_unit β h13 hi hP0 hu) A0 hA0,
    fun Q M k χ h => p.eval β es Q M k χ h⟩
  rw [p.v_eq β es h12 hi hj]
  exact nval_nonneg _ _ _
end Pack
end Formalism.MainNotions.LatticeVariant
