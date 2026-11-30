-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.GS.dist_ps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:21:12.832292+00:00
-- url     : https://prove2.me/submissions/0df92e81-ef5a-4e66-849e-17e1793c80f2

import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Theorems.hex_9c.hex_ef.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_cc__pow_0e7f9c4458e6
import Theorems.hex_79.hex_55.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_ps_letter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable {W : LocWach PD LL O v n} [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.GS
theorem _root_.solution (hR : RD W) (m : ℕ) (hD : ∀ i, ((W.φA ^ m) W.π₀ i).map (IsLocalRing.residue O) ≠ 0)
    (i : ZMod n) : (ps W m i).map (IsLocalRing.residue O) ≠ 0 := by
  rw [ps_letter, map_add, PowerSeries.map_C]
  intro h0
  have hcc : ∀ f : PowerSeries O, PowerSeries.constantCoeff (PowerSeries.map (IsLocalRing.residue O) f) =
      IsLocalRing.residue O (PowerSeries.constantCoeff f) := by
    intro f
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hc : IsLocalRing.residue O ((PD.p : ℕ) : O) = 0 := by
    have := congrArg PowerSeries.constantCoeff h0
    rw [map_add, PowerSeries.constantCoeff_C, hcc, cc_φpow hR m i, map_zero, zero_add, map_zero] at this
    exact this
  rw [hc, map_zero, add_zero] at h0
  exact hD i h0
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
