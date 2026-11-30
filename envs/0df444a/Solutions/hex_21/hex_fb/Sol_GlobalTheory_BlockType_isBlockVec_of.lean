-- Prove2me | solution 1 for GlobalTheory.BlockType.isBlockVec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:05:24.701737+00:00
-- url     : https://prove2.me/submissions/c81b67e6-fa12-4480-8a46-5775a794aebb

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_BlockType_blockChar_eq
import Theorems.hex_ab.hex_63.Thm_GlobalTheory_BlockType_mem_blockGrp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockType
open GlobalTheory.SplitWeil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.BlockType
theorem _root_.solution {r t : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] (χ : kˣ →* ℂˣ)
    (π : Representation ℂ (GL (Fin (r + t)) k) W) (v : W)
    (hv : ∀ h ∈ blockGrp k r t, π h v = blockChar χ h • v) : GlobalTheory.SplitRead.IsBlockVec χ π v := by
  intro h hK h1 h2 u hu
  rw [hv h (mem_blockGrp hK h1 h2), blockChar_eq χ h u hu]
end GlobalTheory.BlockType
