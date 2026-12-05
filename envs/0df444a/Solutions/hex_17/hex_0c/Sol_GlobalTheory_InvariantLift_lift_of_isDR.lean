-- Prove2me | solution 1 for GlobalTheory.InvariantLift.lift_of_isDR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:43.950193+00:00
-- url     : https://prove2.me/submissions/bf7f231f-b69b-48f5-8488-f2db8060e45e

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
import Theorems.hex_ae.hex_03.Thm_GlobalTheory_InvariantLift_core
import Theorems.hex_37.hex_48.Thm_GlobalTheory_InvariantLift_exists_beta
import Theorems.hex_94.hex_d0.Thm_GlobalTheory_InvariantLift_lat_smul
import Theorems.hex_fc.hex_60.Thm_GlobalTheory_InvariantLift_lat_bases
import Theorems.hex_93.hex_f5.Thm_GlobalTheory_InvariantLift_goodO
import Theorems.hex_87.hex_db.Thm_GlobalTheory_InvariantLift_lift_res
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
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.InvariantLift
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (LT : LocTied l P AI)
    (J : ThetaL P AI) (K' : FinExt l) {LL O G : Type} [Field LL] [CommRing O] [Algebra ℚ_[l] LL]
    [Algebra O LL] [Algebra ℤ_[l] O] [TopologicalSpace LL] [Group G] [TopologicalSpace G]
    [IsTopologicalRing LL] [IsModuleTopology ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
    [Module.Finite ℤ_[l] O]
    (hc : ∀ c, algebraMap O LL (algebraMap ℤ_[l] O c) = algebraMap ℚ_[l] LL (algebraMap ℤ_[l] ℚ_[l] c))
    (hd : ∀ c : LL, ∃ (z : ℚ_[l]) (a : O), c = z • algebraMap O LL a)
    (f : ↥(GK K') →* G) (hf : Continuous f) (T : LocLat G ℚ_[l] LL O) (h5 : TateFilteredInvariants (P.PD K'))
    (hdR : IsDR (P.PD K') (resRep ℤ_[l] f hf T).ρ) (a e b : ℤ) (hae : a ≤ e) (heb : e ≤ b)
    (p : Qab (AinfSub l) (xiU AI) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e)
    (hp : ∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) :
    letI : Module ℤ_[l] ↥T.L.T := Module.compHom ↥T.L.T (algebraMap ℤ_[l] O)
    ∀ (ρT : ↥(GK K') →* (↥T.L.T →ₗ[ℤ_[l]] ↥T.L.T)), (∀ g t, (ρT g t : T.V) = T.ρ (f g) (t : T.V)) →
    ∀ z : ↥T.L.T ⊗[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e, (∀ g, repQ AI (GK K') ρT a e g z = z) →
      ∃ (k : ℕ) (x : ↥T.L.T ⊗[ℤ_[l]] Qab (AinfSub l) (xiU AI) a b),
        (∀ g, repQ AI (GK K') ρT a b g x = x) ∧ LinearMap.lTensor ↥T.L.T p x = (l : ℤ_[l]) ^ k • z := by
  letI : Module ℤ_[l] ↥T.L.T := Module.compHom ↥T.L.T (algebraMap ℤ_[l] O)
  intro ρT hρ z hz
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := exists_beta AI LT J K' a
  obtain ⟨n, bT, bV, hb⟩ := lat_bases hc hd T
  have ht := lift_res (R := ℤ_[l]) (P.PD K') f hf T goodO h5 hdR a e
  have hX := xiOK_res AI K'
  have hanti : ∀ c d : ℤ, c ≤ d → (P.PD K').Fil d ≤ (P.PD K').Fil c :=
    fun c d hcd => antitone_int_of_succ_le (P.PD K').Fil_anti hcd
  exact core bT bV T.L.T.subtype.toAddMonoidHom (lat_smul hc T) β b1 hb (l : ℤ_[l])
    (((P.PD K').Fil a).restrictScalars ℚ_[l])
    (((P.PD K').Fil e).restrictScalars ℚ_[l])
    (((P.PD K').Fil b).restrictScalars ℚ_[l])
    ((Mxi (AinfSub l) (xiU AI) e).comap (Mxi (AinfSub l) (xiU AI) a).subtype)
    ((Mxi (AinfSub l) (xiU AI) b).comap (Mxi (AinfSub l) (xiU AI) a).subtype)
    (fun x hx => hanti e b heb hx) b2 (b3 e hae) (b3 b (hae.trans heb)) (b4 b (hae.trans heb))
    (G := ↥(GK K')) (fun g => ρT g) (fun g => actM hX a g)
    (fun g => (T.ρ (f g)).restrictScalars ℚ_[l])
    (fun g => ((P.PD K').actdR g).toLinearMap.restrictScalars ℚ_[l])
    hρ (fun g m => (b5 g m _ rfl).trans (P.PD_actdR K' g _).symm)
    (fun g x hx => (P.PD K').Fil_G g b x hx)
    (fun g => actQab hX a e g) (fun _ _ => rfl) (fun g => actQab hX a b g) (fun _ _ => rfl)
    ht p hp z hz
end GlobalTheory.InvariantLift
