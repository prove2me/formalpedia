-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_cocycle__64052245106a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:54:32.433398+00:00
-- url     : https://prove2.me/submissions/956d0afd-0555-4a8a-900c-3601908afb23

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Theorems.hex_2f.hex_2f.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_mem_Z1D__35f357a5c68d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.UnivLinkPf
theorem _root_.solution {T : LocLat G Qp LL O} {y z : W.DD T} (h : (y, z) ∈ W.wachCocyclesDelta T) :
    ∀ δ ∈ W.DelF, W.γD T δ y = y ∧ W.γD T δ z = z := ((Formalism.MainNotions.LiftingTheory.lifta_mem_Z1DΔ W T y z).mp h).2
end Formalism.MainNotions.N.Ln34.UnivLinkPf
