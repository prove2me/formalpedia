-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.inCell_mul_right_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:46:15.794366+00:00
-- url     : https://prove2.me/submissions/b18f6add-2d1e-4d6e-80f0-d3c5de6fc7d1

import Mathlib
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
import Definitions.hex_68.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_InCellMulRightIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {S : Subgroup (GL (Fin m) k)}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {s : GL (Fin m) k} (hs : s ∈ S) (g : GL (Fin m) k) :
    InCell S (g * s) ↔ InCell S g := by
  constructor
  · rintro ⟨p, y, hy, e⟩
    refine ⟨p, y * s⁻¹, S.mul_mem hy (S.inv_mem hs), ?_⟩
    calc g = g * s * s⁻¹ := by group
      _ = _ := by rw [e]; group
  · rintro ⟨p, y, hy, e⟩
    exact ⟨p, y * s, S.mul_mem hy hs, by rw [e]; group⟩
end DiscreteGroups.sglob.DzType
