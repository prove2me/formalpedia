-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TBOne.cob_of_strict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:45.185017+00:00
-- url     : https://prove2.me/submissions/68b6784a-6d82-44cb-b31d-ad3ed915ef42

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotient
import Theorems.hex_67.hex_74.Thm_GlobalTheory_CompanionTheory_TBOne_exists_beta_unit
import Theorems.hex_8f.hex_7c.Thm_GlobalTheory_CompanionTheory_TBOne_exists_rational
import Theorems.hex_62.hex_c6.Thm_GlobalTheory_CompanionTheory_TBOne_cob_of_rational
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TBOne
open TensorProduct Module GlobalTheory.InvariantLift
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
set_option maxHeartbeats 4000000
namespace GlobalTheory.CompanionTheory.TBOne
theorem _root_.solution (AI : LocAinf l P) (LT : LocTied l P AI) (J : ThetaL P AI) (K LL : FinExt l)
    (Yt T Z : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (ι : LatHom T.L Yt.L) (π : LatHom Yt.L Z.L)
    (hse : IsSESLat (Qp := ℚ_[l]) ι π) (hZ : ∀ g x, Z.ρ g x = x) (hdR : IsDR (P.PD K) Yt.ρ)
    (yt : Yt.V) (f : ↥(GK K) → ↥T.L.T) (hf : ∀ g, ι.f (f g : T.V) = Yt.ρ g yt - yt)
    (e j : ℕ) (hle : Gj K j ≤ GK K)
    (one : ↥(Mxi (AinfSub l) (xiU AI) 0)) (hone : (one : WCb l) = 1) :
    letI := zlMod LL T
    ∃ k : ℕ, IsCob (repQ AI (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) 0 ((e : ℤ) + 1))
      (fun g => (l : ℤ_[l]) ^ k • (f (Subgroup.inclusion hle g) ⊗ₜ[ℤ_[l]]
        (Submodule.Quotient.mk one : Qab (AinfSub l) (xiU AI) 0 ((e : ℤ) + 1)))) := by
  obtain ⟨β, b1, b2, b3, b4, b5, b6⟩ := exists_beta_unit AI LT J K 0
  have hβ1 : β one = 1 := b6 rfl one hone
  have h1F : (1 : P.R.BdR) ∈ (P.PD K).Fil 0 := hβ1 ▸ b2 one
  have hpos : (0 : ℤ) ≤ (e : ℤ) + 1 := by omega
  obtain ⟨w, hwF, hcob⟩ := exists_rational AI LT K LL h1F Yt T Z ι π hse hZ hdR yt f hf
  exact cob_of_rational AI K LL T f e j hle one β b1 (b3 _ hpos) (b4 _ hpos) b5 hβ1 w hwF hcob
end GlobalTheory.CompanionTheory.TBOne
