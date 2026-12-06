-- Prove2me | solution 2 for GlobalTheory.InvariantLift.lift_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:48:02.03609+00:00
-- url     : https://prove2.me/submissions/7946dd5a-5652-444b-bae4-7a57685996af

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_d2.hex_04.Thm_GlobalTheory_InvariantLift_denom
import Theorems.hex_05.hex_19.Thm_GlobalTheory_InvariantLift_finOL
import Theorems.hex_07.hex_d2.Thm_GlobalTheory_InvariantLift_modTopLL
import Theorems.hex_87.hex_81.Thm_GlobalTheory_InvariantLift_isDR_lev
import Theorems.hex_17.hex_0c.Thm_GlobalTheory_InvariantLift_lift_of_isDR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.InvariantLift
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (LT : LocTied l P AI)
    (J : Nonempty (ThetaL P AI)) (HW : LocHW l P) (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (a e b : ℤ) (j : ℕ)
    (hle : Gj K j ≤ GK K) (hj : s ≤ j) (hae : a ≤ e) (heb : e ≤ b)
    (h5 : TateFilteredInvariants (P.PD (lev K j))) (h7 : fontCore (P.PD (lev K j)))
    (hcr : finrank ↥LL.1 ↥(⨅ g : (HW.W K s LL h).GKs,
        LinearMap.ker (actVB (P.PD K) T.ρ (g : ↥(GK K)) - LinearMap.id)) =
      finrank ℚ_[l] ↥(K0 K) * finrank ↥LL.1 T.V)
    (p : Qab (AinfSub l) (xiU AI) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e)
    (hp : ∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) :
    letI := zlMod LL T
    ∀ z : ↥T.L.T ⊗[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e,
      (∀ g, repQ AI (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) a e g z = z) →
      ∃ (k : ℕ) (x : ↥T.L.T ⊗[ℤ_[l]] Qab (AinfSub l) (xiU AI) a b),
        (∀ g, repQ AI (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) a b g x = x) ∧
        LinearMap.lTensor ↥T.L.T p x = (l : ℤ_[l]) ^ k • z := by
  obtain ⟨J⟩ := J
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI := modTopLL LL
  haveI := finOL LL
  have hle' : GK (lev K j) ≤ GK K := hle
  have hdR := isDR_lev P HW K s LL h j hj hle' T h7 hcr
  letI := zlMod LL T
  exact lift_of_isDR AI LT J (lev K j) (LL := ↥LL.1) (O := ↥(OL LL)) (G := ↥(GK K))
    (fun _ => rfl) (denom LL) (Subgroup.inclusion hle') (continuous_inclusion hle') T
    h5 hdR a e b hae heb p hp ((actTZ LL T).comp (Subgroup.inclusion hle'))
    (fun _ _ => rfl)
end GlobalTheory.InvariantLift
