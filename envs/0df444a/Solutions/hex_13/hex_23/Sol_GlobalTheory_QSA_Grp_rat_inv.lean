-- Prove2me | solution 1 for GlobalTheory.QSA.Grp.rat_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:47:58.419073+00:00
-- url     : https://prove2.me/submissions/cce53995-9800-4ac5-9e48-13204e5a5628

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupProperties
import Theorems.hex_75.hex_47.Thm_GlobalTheory_QSA_Grp_star_mul_eq
import Theorems.hex_e9.hex_33.Thm_GlobalTheory_QSA_Grp_rat_mul
import Theorems.hex_08.hex_45.Thm_GlobalTheory_QSA_Grp_rat_one
import Theorems.hex_f6.hex_76.Thm_GlobalTheory_QSA_mul_star_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Grp
variable {F : Type} [Field F] [NumberField F] {a b : F}
namespace GlobalTheory.QSA.Grp
theorem _root_.solution {γ : ℍ[F, a, b]} (hγ : nrm γ = 1) :
    rat γ * rat (star γ) = 1 ∧ rat (star γ) * rat γ = 1 := by
  constructor
  · rw [← rat_mul, mul_star_eq, hγ, map_one, rat_one]
  · rw [← rat_mul, star_mul_eq, hγ, map_one, rat_one]
end GlobalTheory.QSA.Grp
