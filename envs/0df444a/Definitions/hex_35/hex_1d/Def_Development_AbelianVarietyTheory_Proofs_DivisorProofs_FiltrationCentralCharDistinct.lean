-- Prove2me | Definitions.hex_35.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharDistinct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharDistinct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:24.945946+00:00
-- url     : https://prove2.me/theorems/351dc3da-ae43-5521-bc02-78c836f1ec57
-- title:
--   Filtration Central Char Distinct
-- statement:
--   Definitions and structural lemmas for Filtration Central Char Distinct, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharDistinct.lean

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FiltLevi
section General
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G Y}
def descend (S T : Subrepresentation ρ) (f : ρ.IntertwiningMap τ) (hf : ∀ v ∈ T.toSubmodule, f v = 0) :
    (subQuot S T).IntertwiningMap τ where
  toLinearMap := (T.toSubmodule.comap S.toSubmodule.subtype).liftQ (f.toLinearMap ∘ₗ S.toSubmodule.subtype)
    (fun x hx => by
      rw [LinearMap.mem_ker]
      exact hf _ hx)
  isIntertwining' g := by
    apply Submodule.linearMap_qext
    ext x
    exact f.isIntertwining ρ τ g x
end General
end GlobalTheory.FiltLevi
namespace GlobalTheory.FiltLevi
end GlobalTheory.FiltLevi


