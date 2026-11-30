-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SatPW.satPCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:41:09.52874+00:00
-- url     : https://prove2.me/submissions/13053f56-5e39-4e48-a01f-535c0b7902ef

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Theorems.hex_6a.hex_75.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_linInd___pow_ee705bff1fcb
import Theorems.hex_a6.hex_a7.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_satP_basis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_d4.hex_9a.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_add_p
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_dc.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_one
import Theorems.hex_7e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_qpow
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_21.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_EE_of_UPi
import Theorems.hex_72.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_nzd_O
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_4d.hex_5b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_Eat____f9f0fd1a668c
import Theorems.hex_0e.hex_87.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi____8407c50ce5f6
import Theorems.hex_be.hex_bb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatPW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers Formalism.MainNotions.UnusedSlot80.SatW
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.SatPW
theorem _root_.solution (hinj : Function.Injective (algebraMap O LL))
    (h9 : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → Formalism.MainNotions.DeltaInvariantLattices.p9 W T) :
    Formalism.MainNotions.ArcLiftingSetup.SATPcore W := by
  rintro ⟨hbij, hs, hp⟩ T c e f f' hT hf hf' x hx ⟨k, z, hz, hk⟩
  obtain ⟨hring, hmod⟩ := (h9 T hT hs hp).2.2 (finrank_one_of_bij' hbij)
  obtain ⟨h3, h6⟩ := ring_clauses W hring
  obtain ⟨⟨r, b, hb, huniq, hΔ⟩, _⟩ := hmod
  have hU : ∀ g ∈ Formalism.MainNotions.ArcLiftingSetup.PiPs W, UPi PD.p g := fun g hg => by
    refine Submonoid.closure_induction (fun z hz => ?_) (UPi.one _) (fun _ _ _ _ ha hb => ha.mul hb) hg
    rcases hz with rfl | ⟨s, rfl⟩
    · exact UPi_π₀ W h3
    · exact UPi_qpow W h3 h6 s
  have hq : IsUnit (algebraMap (LetA O n) W.EE W.q) := by
    obtain ⟨w, hw⟩ := hring.2.2.2.2.1
    rw [hw, Eat_π₀]
    exact isUnit_EE_of_UPi W ((UPi.unit _ w).mul (UPi_π₀ W h3).add_p)
  exact satP_basis W (p_nzd_O W hinj) T b hb hΔ c e (linInd_φ_pow W T hT hs b hb huniq hq e)
    (hU f hf) (hU f' hf') x hx k z hz hk
end Formalism.MainNotions.UnusedSlot80.SatPW
