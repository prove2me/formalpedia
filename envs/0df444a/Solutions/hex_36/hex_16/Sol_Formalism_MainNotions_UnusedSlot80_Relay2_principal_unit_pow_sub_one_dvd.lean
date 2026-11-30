-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.principal_unit_pow_sub_one_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:11:33.533046+00:00
-- url     : https://prove2.me/submissions/def0607d-c685-4f7c-9ef2-9aa9aa53b4d8

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (r : ℕ)
    (hv : v (algebraMap O LL (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1)) = ((1 + padicValNat PD.p r : ℕ) : WithTop ℚ)) :
    ∃ e : O, e * (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1) = ((PD.p : ℕ) : O) ^ (1 + padicValNat PD.p r) := by
  set t := 1 + padicValNat PD.p r
  set u := algebraMap O LL (Formalism.MainNotions.LiftingTheory.u₁ W ^ r - 1)
  have hu0 : u ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hv; exact WithTop.top_ne_coe hv
  have hvl : v ((PD.p : LL) ^ t) = ((t : ℕ) : WithTop ℚ) := by
    rw [AddValuation.map_pow, W.v_l, nsmul_one]
  have h0 : 0 ≤ v ((PD.p : LL) ^ t * u⁻¹) := by
    have hmul := v.map_mul ((PD.p : LL) ^ t * u⁻¹) u
    rw [inv_mul_cancel_right₀ hu0, hvl, hv] at hmul
    rcases hx : v ((PD.p : LL) ^ t * u⁻¹) with _ | q
    · exact le_top
    · rw [hx] at hmul
      have h' : (((t : ℕ) : ℚ) : WithTop ℚ) = ((q + ((t : ℕ) : ℚ) : ℚ) : WithTop ℚ) := by
        rw [WithTop.coe_add, WithTop.coe_natCast]; exact hmul
      have h'' := WithTop.coe_injective h'
      have hq : q = 0 := by linarith
      rw [hq]; rfl
  obtain ⟨e, he⟩ := hO2 _ h0
  refine ⟨e, hinj ?_⟩
  rw [map_mul, he, map_pow, map_natCast, inv_mul_cancel_right₀ hu0]
end Formalism.MainNotions.UnusedSlot80.Relay2
