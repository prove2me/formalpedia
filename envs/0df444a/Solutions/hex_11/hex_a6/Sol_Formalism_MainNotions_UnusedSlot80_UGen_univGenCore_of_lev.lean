-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UGen.univGenCore_of_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:06:45.272115+00:00
-- url     : https://prove2.me/submissions/c89a1823-2143-4a58-a4d4-080585889c4b

import Definitions.hex_55.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_SingleMemSpan
import Definitions.hex_d5.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvalZeroXEqUniformizer
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneratorsOfUnits
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_6d.hex_7c.Thm_Formalism_MainNotions_UnusedSlot80_UGen_finLev_of
import Theorems.hex_5d.hex_d7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UGen_p_ne_zero_O__8835f3f4d59c
import Theorems.hex_36.hex_4f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UGen_univGenCore_of__f0af4877a93c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.UGen
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] [NeZero n]
    [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] [Fintype (K →ₐ[Qp] LL)]
    (W : LocWach PD LL O v n) (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hpu : ¬ IsUnit ((PD.p : ℕ) : O))
    (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hKL : KillerLevCore W) (hS : PsStable W)
    (hRAT : CutU.RATCore W)
    (hInv : ∀ (A : ArcP n) (c : ZMod n), c ∈ A.cuts → ∀ s < A.len c, InvLevAt W s) :
    Formalism.MainNotions.UnusedSlot80.UnivC.UnivGenCore PD W :=
  univGenCore_of' W hinj hO2 hpu hR hKL hS hRAT hInv (finLev_of W hR (p_ne_zero_O' W) hpu)
end Formalism.MainNotions.UnusedSlot80.UGen
