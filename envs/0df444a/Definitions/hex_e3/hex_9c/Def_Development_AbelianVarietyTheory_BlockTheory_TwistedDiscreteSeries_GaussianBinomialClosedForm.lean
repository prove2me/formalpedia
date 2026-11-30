-- Prove2me | Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:17:12.051048+00:00
-- url     : https://prove2.me/theorems/e39cddd0-743e-4d83-95b2-8c8c9ac575b3
-- title:
--   Gaussian Binomial Closed Form
-- statement:
--   Definitions and structural lemmas for Gaussian Binomial Closed Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/GaussianBinomialClosedForm.lean

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
open MeasureTheory Formalism.UG GlobalTheory.Doubling GlobalTheory.PRep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
abbrev GD (σ : L →+* L) (n : ℕ) : Subgroup (GL (Fin (n + n)) L) := UJ σ (dblGram finSumFinEquiv (antiJ L n))
def KD (σ : L →+* L) (n : ℕ) : Subgroup (GD σ n) := (intPts (intL L).subtype (GD σ n)).subgroupOf (GD σ n)
abbrev PD (σ : L →+* L) (n : ℕ) : Subgroup (GD σ n) := siegelOf finSumFinEquiv (GD σ n).subtype
abbrev aD (σ : L →+* L) (n : ℕ) : PD σ n →* Lˣ := aOf finSumFinEquiv (GD σ n).subtype
def io1 (σ : L →+* L) (n : ℕ) (g : GU σ n) : GD σ n := ioU σ finSumFinEquiv (J := antiJ L n) rfl (g, 1)
def IsUnr (χ : Lˣ →* ℂˣ) : Prop := ∀ u : Lˣ, Valued.v (u : L) = 1 → χ u = 1
def secVal (q : ℕ) (χ : Lˣ →* ℂˣ) (t : ℂ) (a : Lˣ) : ℂ := χ a * (q : ℂ) ^ (-(2 * (ordL (a : L) : ℂ) * t))
def IsSphSec (σ : L →+* L) (q n : ℕ) (χ : Lˣ →* ℂˣ) (s : ℂ) (Φ : GD σ n → ℂ) : Prop :=
  ∀ (p : PD σ n), ∀ k ∈ KD σ n, Φ (p * k) = secVal q χ (s + (n : ℂ) / 2) (aD σ n p)
def IsZonal {σ : L →+* L} {n : ℕ} (ϖ : L) (q : ℕ) (α : Fin (n / 2) → ℂˣ) (w : GU σ n → ℂ) : Prop :=
  IsBiInv (KU σ n) w ∧ w 1 = 1 ∧
    ∀ h ∈ Hecke ℂ (KU σ n), hAct (KU σ n) h w 1 = SatU ϖ q h fun i => (α i : ℂ)
def varX (q n : ℕ) (ε s : ℂ) : ℂ := ε * (q : ℂ) ^ (-(2 * s + n))
def varY (q : ℕ) (ε s : ℂ) : ℂ := ε * (q : ℂ) ^ (-(2 * s + 1))
def Domain {r : ℕ} (y : ℂ) (α : Fin r → ℂˣ) : Prop :=
  ‖y‖ < 1 ∧ ∀ i, ‖y‖ * ‖(α i : ℂ)‖ < 1 ∧ ‖y‖ * ‖(α i : ℂ)‖⁻¹ < 1
def closedForm (q n : ℕ) (X y : ℂ) (α : Fin (n / 2) → ℂˣ) : ℂ :=
  (∏ j ∈ Finset.range n, (1 - (-(q : ℂ)) ^ j * X)) *
    (∏ i, (1 - y * (α i : ℂ))⁻¹ * (1 - y / (α i : ℂ))⁻¹) * (if Odd n then (1 - y)⁻¹ else 1)
def stdL (q n : ℕ) (α : Fin (n / 2) → ℂˣ) (ε z : ℂ) : ℂ :=
  GlobalTheory.LFun.eulerFac (GlobalTheory.LGrp.bcParam n α) (ε * ((q ^ 2 : ℕ) : ℂ) ^ (-z))
def etaL (q k : ℕ) (z : ℂ) : ℂ := (1 - (-1) ^ k * (q : ℂ) ^ (-z))⁻¹
def dFac (q n m : ℕ) (s : ℂ) : ℂ := ∏ i ∈ Finset.range n, etaL q (m + i) (2 * s + n - i)
def UnramDoublingInert : Prop :=
  ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : Lˣ) (σ : L →+* L) (q n : ℕ),
    IsUnramInv (ϖ : L) σ q →
    ∀ [MeasurableSpace (GU σ n)] [BorelSpace (GU σ n)] (μ : Measure (GU σ n)) [μ.IsHaarMeasure],
    μ (KU σ n) = 1 →
    ∀ (χ : Lˣ →* ℂˣ), IsUnr χ → ∀ (s : ℂ) (Φ : GD σ n → ℂ), IsSphSec σ q n χ s Φ →
    ∀ (α : Fin (n / 2) → ℂˣ) (w : GU σ n → ℂ), IsZonal (ϖ : L) q α w →
      (Domain (varY q (χ ϖ) s) α →
        Integrable (fun g => Φ (io1 σ n g) * w g) μ ∧
        ∫ g, Φ (io1 σ n g) * w g ∂μ = closedForm q n (varX q n (χ ϖ) s) (varY q (χ ϖ) s) α ∧
        ∀ m : ℕ, (χ ϖ : ℂ) = (-1) ^ m →
          ∫ g, Φ (io1 σ n g) * w g ∂μ = stdL q n α (χ ϖ) (s + 1 / 2) / dFac q n m s) ∧
      (n ≤ 1 → Integrable (fun g => Φ (io1 σ n g) * w g) μ ∧ ∫ g, Φ (io1 σ n g) * w g ∂μ = 1)
example (q : ℕ) (ε s : ℂ) (α : Fin (1 / 2) → ℂˣ) (h : varY q ε s ≠ 1) :
    closedForm q 1 (varX q 1 ε s) (varY q ε s) α = 1 := by
  have : varX q 1 ε s = varY q ε s := by simp [varX, varY]
  simp [closedForm, this, sub_ne_zero.2 h.symm]
end GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
end


