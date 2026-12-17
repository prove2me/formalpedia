-- Prove2me | solution 1 for GlobalTheory.RealMult.rule_eq_of_agree_rapoport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:29:18.600223+00:00
-- url     : https://prove2.me/submissions/2ce22da0-cb80-44ad-bd49-577a07ba5483

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleEqOfAgreeRapoportOfLevel
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatCoverWithLevel
import Definitions.hex_38.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleEqOfAgreeRapoport
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_RealMult_exists_faithfullyFlat_level
import Theorems.hex_78.hex_6a.Thm_GlobalTheory_RealMult_rule_eq_of_agree_rapoport_of_level
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult
theorem _root_.solution : GlobalTheory.Published.DelignePappasModel → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (R₀ : Type) [CommRing R₀]
  (k : ℕ) (r s : Rule (trivialObjectCondition 𝔠) R₀ k),
  (∀ (R : Type) [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R)), X.IsRapoport → ∀ δ : X.DetGen,
    r.val R X trivial δ = s.val R X trivial δ) → r = s :=
  GlobalTheory.RealMult.rule_eq_of_agree_rapoport_of_level GlobalTheory.RealMult.exists_faithfullyFlat_level
end GlobalTheory.RealMult
