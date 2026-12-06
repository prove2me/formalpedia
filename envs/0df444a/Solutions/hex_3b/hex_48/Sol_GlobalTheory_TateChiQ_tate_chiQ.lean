-- Prove2me | solution 1 for GlobalTheory.TateChiQ.tate_chiQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:55:31.201491+00:00
-- url     : https://prove2.me/submissions/fcb9fe40-ef92-4e48-92f1-608ac5b7967c

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_b7.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormOfVOne
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateNoTwistedInvariantsComplexPadic
import Theorems.hex_6d.hex_59.Thm_GlobalTheory_TateChiQ_chiZ_coe
import Theorems.hex_d9.hex_b5.Thm_GlobalTheory_TateChiQ_chiZ_cyc
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_TateChiQ_twist_fin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_1d.Thm_P2M_GlobalTheory_MemLoc_TateTwist__C_algebraMap_2466d7673880


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.TateChiQ
open GlobalTheory.MemLoc.TateTwist (σC_algebraMap)
namespace GlobalTheory.TateChiQ
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (m : ℤ), m ≠ 0 → ∀ x : ℂ_[l], (∀ g : ↥(GK K), Per.σC (g : GQ l) x = ((((P.χQ (g : GQ l)) ^ m : ℚ_[l]ˣ) : ℚ_[l]) : ℂ_[l]) * x) → x = 0 := by
  intro l _ P AI _ K m hm x hx
  refine twist_fin P.ζQ (chiZ P) P.ζQ_zero P.ζQ_succ P.ζQ_one (chiZ_cyc P) K (-m) x (neg_ne_zero.2 hm) fun g hg => ?_
  have h1 := hx ⟨g, hg⟩
  have e : ((((P.χQ g) ^ m : ℚ_[l]ˣ) : ℚ_[l]) : ℂ_[l]) = (algebraMap ℚ_[l] ℂ_[l] ((P.χQ g : ℚ_[l]ˣ) : ℚ_[l])) ^ m := by
    have e0 : ((((P.χQ g) ^ m : ℚ_[l]ˣ) : ℚ_[l]) : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] ((((P.χQ g) ^ m : ℚ_[l]ˣ) : ℚ_[l])) := rfl
    rw [e0, Units.val_zpow_eq_zpow_val, map_zpow₀]
  have hne : algebraMap ℚ_[l] ℂ_[l] ((P.χQ g : ℚ_[l]ˣ) : ℚ_[l]) ≠ 0 :=
    (map_ne_zero _).2 (Units.ne_zero _)
  change Per.σC g x = _ at h1
  rw [chiZ_coe, h1, e, zpow_neg, mul_assoc, mul_comm x, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hne), one_mul]
end GlobalTheory.TateChiQ
