-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.NTB.ps_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:22.710623+00:00
-- url     : https://prove2.me/submissions/e32d605c-7487-44a8-af8c-da46cc13f85b

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
import Theorems.hex_b3.hex_6d.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__pow____dvd_bf188308351f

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
variable {W}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
theorem _root_.solution (hR : GS.RD W) {s k : ℕ} (hk : k < s) : ∃ h ∈ W.AΔ, ps W s = lA W + ps W k * h := by
  obtain ⟨h, hh, he⟩ := φpow_π₀_dvd hR s k hk
  refine ⟨h, hh, ?_⟩
  have e : ps W s = (W.φA ^ s) W.π₀ + lA W := by
    unfold ps qA
    rw [map_add]
    congr 1
    unfold lA
    exact map_natCast _ _
  rw [e, he]
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
