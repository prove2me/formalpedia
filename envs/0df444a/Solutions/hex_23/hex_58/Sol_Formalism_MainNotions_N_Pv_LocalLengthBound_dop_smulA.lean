-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.dop_smulA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:56:45.311164+00:00
-- url     : https://prove2.me/submissions/7db31149-3061-4dc8-aeff-77eb04a2b820

import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_1f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW__D_smulA__1cb2a29d54bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (T : LocLat G Qp LL O) (hπU : IsUnit (algebraMap (LetA O n) W.EE W.π₀))
    (dop : W.DD T →ₗ[O] W.DD T) (hdop : ∀ z, W.π₀ • dop z = W.γ T z - z) {r r' : LetA O n}
    (hr : W.γA W.gam r - r = W.π₀ * r') (y : W.DD T) :
    dop (r • y) = W.γA W.gam r • dop y + r' • y := by
  have hγ : W.γ T (r • y) = W.γA W.gam r • W.γ T y := Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA' W T W.gam r y
  apply (hπU.smul_left_cancel).mp
  rw [algebraMap_smul, algebraMap_smul, hdop, smul_add, smul_smul W.π₀ (W.γA W.gam r), mul_comm,
    ← smul_smul, hdop, smul_smul W.π₀ r', ← hr, hγ, smul_sub, sub_smul]
  abel
end Formalism.MainNotions.N.Pv.LocalLengthBound
