-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:55:40.751216+00:00
-- url     : https://prove2.me/submissions/3c1cda0b-4fe0-4660-bd83-e4fee361c1c8

import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
import Theorems.hex_5e.hex_0b.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_Eat
import Theorems.hex_29.hex_79.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_aeval_lin
import Theorems.hex_dc.hex_a4.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_is_root
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2d.hex_1d.Thm_Formalism_MainNotions_N_Ln34_DescentValuation_u3downPf_lev_E


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
  [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] {s' : ℕ} {π' : LetA O n}
  {E : ZMod n → Polynomial O} (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 2 s' π' E) (hs : 2 * s' = PD.p - 1)
  (hs1 : 1 ≤ s') (c : ZMod n)
omit [IsDomain O] [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
include hinj hp9
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {ζ : LL} (hζ : IsPrimitiveRoot ζ PD.p) {r : O}
    (hr : constantCoeff (W.lev c ζ π') = algebraMap O LL r) :
    ∃ u, yR W π' c r ζ = X * u ∧ IsUnit u := by
  obtain ⟨E₁, hE₁⟩ := Polynomial.dvd_iff_isRoot.2 (is_root W hinj hp9 c hζ hr)
  obtain ⟨-, -, -, -, ⟨w, hw⟩, -⟩ := hp9
  obtain ⟨e₁, he, he₁⟩ := u3downPf_lev_E W c ζ hζ _ w hw
  obtain ⟨u, hu⟩ : X ∣ yR W π' c r ζ := by
    rw [X_dvd_iff, yR, map_sub, hr, constantCoeff_C, sub_self]
  refine ⟨u, hu, ?_⟩
  rw [lev_Eat, hE₁, map_mul, aeval_lin, hu, mul_assoc] at he
  have h2 := mul_left_cancel₀ X_ne_zero he
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  intro h0
  apply he₁
  rw [← h2, map_mul, h0, zero_mul]
end Formalism.MainNotions.N.Ln34.LevelExpansions
