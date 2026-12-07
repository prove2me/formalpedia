-- Prove2me | solution 1 for GlobalTheory.AcrisK.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:22:03.613584+00:00
-- url     : https://prove2.me/submissions/fad09593-38bc-40cc-902a-11a2c0a1d5d9

import Mathlib
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Theorems.hex_7c.hex_3f.Thm_GlobalTheory_DiscEval_exists_isEval_rate
import Theorems.hex_dc.hex_12.Thm_GlobalTheory_MemLoc_TFil_isUnit_l
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_RingBasics_isUnit_l
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.DiscEval
open GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AcrisK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
variable {K}
variable (K)
variable {K}
namespace GlobalTheory.AcrisK
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l),
    IsAdicComplete (Ideal.span {(l : CK K)}) (CK K) ∧ Function.Injective (toB K) ∧
    (∀ b, equivPK K (inP K b) = b ⊗ₜ[W0 K] (1 : ↥K.1)) ∧ (∀ c, equivPK K (inK K c) = (1 : BcrisP l) ⊗ₜ[W0 K] c) ∧
    ∀ (π : ↥(OL K)) (hπ : Irreducible π) (f : PowerSeries ↥(OL K)) (hf : IsLubinTateSeries π f) (x : AK K),
      thetaK K x = 0 →
      (∃ D N : ℕ, 0 < N ∧ ∀ k : ℕ, ∃ z : CK K,
        (l : BK K) ^ D * (inK K (PowerSeries.coeff k (LTLog.log ↥K.1 hπ hf)) * toB K (ofA K x) ^ k) =
          toB K ((l : CK K) ^ (k / N) * z)) ∧
      ∃! y : BK K, ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ z : CK K,
        ∑ k ∈ Finset.range n, inK K (PowerSeries.coeff k (LTLog.log ↥K.1 hπ hf)) * toB K (ofA K x) ^ k - y =
          toB K ((l : CK K) ^ r * z) := by
  intro l _ K
  refine ⟨complete_l K, toB_injective K, toPK_inP K, toPK_inK K, fun π hπ f hf x hx =>
    ⟨?_, existsUnique_ev (onDisc_log hπ hf) hx⟩⟩
  obtain ⟨-, -, D, N, hN, h, -⟩ := exists_isEval_rate (isUnit_l K) (fun c => (inK_oK K c).symm)
    (onDisc_log hπ hf) (exists_l_dvd_pow hx)
  exact ⟨D, N, hN, h⟩
end GlobalTheory.AcrisK
