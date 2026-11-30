-- Prove2me | solution 1 for GlobalTheory.Cyc.DictKs.norm_eq_of_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:19:39.159181+00:00
-- url     : https://prove2.me/submissions/e978c106-ef42-4c91-975c-b0ff1e1abe38

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_Cyc_DictKs_le_v_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.DictKs
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.DictKs
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) (x : ℚ_[l]) (k : ℕ)
    (h : P.v LL (algebraMap ℚ_[l] ↥LL.1 x) = k) : ‖x‖ = (l : ℝ) ^ (-(k : ℤ)) := by
  apply le_antisymm ((le_v_iff P LL x k).1 h.ge)
  by_contra hlt
  push Not at hlt
  have h2 : ‖x‖ ≤ (l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one]
    have e : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by
      push_cast
      ring
    rw [e]
    exact hlt
  rw [← le_v_iff P LL, h] at h2
  have h3 : (((k + 1 : ℕ) : ℚ) : WithTop ℚ) ≤ ((k : ℚ) : WithTop ℚ) := by exact_mod_cast h2
  rw [WithTop.coe_le_coe] at h3
  push_cast at h3
  linarith
end GlobalTheory.Cyc.DictKs
