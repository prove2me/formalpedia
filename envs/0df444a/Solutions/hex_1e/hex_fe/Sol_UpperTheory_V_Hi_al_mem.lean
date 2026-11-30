-- Prove2me | solution 1 for UpperTheory.V.Hi.al_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:41:21.955423+00:00
-- url     : https://prove2.me/submissions/7ad1c45c-c8cb-4b03-ace2-4c42f2a8fd4f

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory UpperTheory.V UpperTheory.V.Hi
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
namespace UpperTheory.V.Hi
theorem _root_.solution (j : ℕ) : al k n j ∈ (glData k n).P :=
  ⟨_, fun i i' h => by
    have : (i : ℕ) ≤ i' := h
    change (if (i' : ℕ) < j then (1 : ℤ) else 0) ≤ if (i : ℕ) < j then 1 else 0
    split_ifs <;> omega, rfl⟩
end UpperTheory.V.Hi
