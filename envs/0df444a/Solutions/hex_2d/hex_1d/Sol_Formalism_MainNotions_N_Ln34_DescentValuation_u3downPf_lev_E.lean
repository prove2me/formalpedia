-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.DescentValuation.u3downPf_lev_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:20:45.364245+00:00
-- url     : https://prove2.me/submissions/8b6d2be5-80f0-4e6e-95e5-907c2a76a8b0

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_a3.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3downPfFildRConst
import Theorems.hex_48.hex_a0.Thm_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_cc_unit
import Theorems.hex_00.hex_f7.Thm_Formalism_MainNotions_N_Ln34_framepf_lev_q_simple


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
theorem _root_.solution (c : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p) (Eπ : LetA O n)
    (w : (LetA O n)ˣ) (hw : W.q = (w : LetA O n) * Eπ) :
    ∃ e₁ : PowerSeries LL, W.lev c ζ Eπ = PowerSeries.X * e₁ ∧ PowerSeries.constantCoeff e₁ ≠ 0 := by
  obtain ⟨u, hu, hu0⟩ := framepf_lev_q_simple W c ζ hζ
  have hE : Eπ = ((w⁻¹ : (LetA O n)ˣ) : LetA O n) * W.q := by
    rw [hw, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨W.lev c ζ ((w⁻¹ : (LetA O n)ˣ) : LetA O n) * u, ?_, ?_⟩
  · rw [hE, map_mul, hu]; ring
  · rw [map_mul]
    exact mul_ne_zero (u3downPf_cc_unit W c ζ w⁻¹) hu0
end Formalism.MainNotions.N.Ln34.DescentValuation
