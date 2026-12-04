-- Prove2me | solution 1 for GlobalTheory.CongLevel.extendByIdOnLastCoordsLinearEquiv_mem_firstRowGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:32:26.444039+00:00
-- url     : https://prove2.me/submissions/5b6469dd-4257-4ec1-8521-3f6d2b2289c0

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Theorems.hex_54.hex_f4.Thm_GlobalTheory_CongLevel_extE_inv
import Theorems.hex_5f.hex_62.Thm_GlobalTheory_CongLevel_extE_R1cond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {k : Type} [CommRing k] {n : ℕ} (c : ℕ)
namespace GlobalTheory.CongLevel
theorem _root_.solution (κ : (Fin n → k) ≃ₗ[k] (Fin n → k)) : extE c κ ∈ Loc.R1 k n c :=
  ⟨extE_R1cond c κ, by rw [extE_inv]; exact extE_R1cond c _⟩
end GlobalTheory.CongLevel
