-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_cc____4f8eb1550dad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:48:08.688895+00:00
-- url     : https://prove2.me/submissions/9064adf3-5ba0-409b-bb89-b5bf27f17b50

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_a3.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3downPfFildRConst
import Theorems.hex_48.hex_a0.Thm_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_cc_unit
import Theorems.hex_b3.hex_c0.Thm_P2M_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_cc___162c245050cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.DescentValuation
theorem _root_.solution (c : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p) (π' : LetA O n) (s' : ℕ)
    (w : (LetA O n)ˣ) (hw : π' = (w : LetA O n) * letπ ^ s') :
    PowerSeries.constantCoeff (W.lev c ζ π') ≠ 0 := by
  rw [hw, map_mul, map_pow, map_mul, map_pow]
  exact mul_ne_zero (u3downPf_cc_unit W c ζ w) (pow_ne_zero _ (u3downPf_cc_π W c ζ hζ))
end Formalism.MainNotions.N.Ln34.DescentValuation
