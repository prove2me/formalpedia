-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_smul_mem_N__7ff2c58a42ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:16:23.387364+00:00
-- url     : https://prove2.me/submissions/b0513415-acf8-4ce0-b758-2cedb11f395f

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
import Theorems.hex_a3.hex_70.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__D_smulA_0f1d6466d1e9
import Theorems.hex_85.hex_2b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__D_smulA_d71d56fe7302


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
theorem _root_.solution (T : LocLat G Qp LL O) {a : LetA O n} (ha : a ∈ W.AΔ) {y : W.DD T}
    (hy : y ∈ W.NΔ T) : a • y ∈ W.NΔ T := by
  have ha' : ∀ δ ∈ W.DelF, W.γA δ a = a := ha
  have hy' : y ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ y = y := hy
  show a • y ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ (a • y) = a • y
  refine ⟨(W.N T).smul_mem a hy'.1, fun δ hδ => ?_⟩
  rw [γD_smulA W T δ a y, ha' δ hδ, hy'.2 δ hδ]
end Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
