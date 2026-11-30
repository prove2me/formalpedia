-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.unipotentIntegral_preserves_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:26:59.695221+00:00
-- url     : https://prove2.me/submissions/c16ec25a-6581-4c14-861e-c7d9faa4726d

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (D : Formalism.BasicNotions.D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ N0 F0 Λ)
    {v : (VS D).V} (hv : v ∈ Λ) : n v ∈ Λ := by
  obtain ⟨hL, -, -⟩ := hn
  obtain ⟨⟨-, hg⟩, -, -⟩ := hL
  unfold Formalism.HermitianLatticesTheory.gmap at hg
  rw [← hg]
  exact Submodule.mem_map_of_mem hv
end PI.UnitaryGroupMassFormula.CntFormula
