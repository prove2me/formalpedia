-- Prove2me | solution 1 for PositivityTheory.Sph.Stab.not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:52.771848+00:00
-- url     : https://prove2.me/submissions/8034904f-1097-4a27-912b-bcfae3439e60

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_64.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaSubSup
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
variable {S A : Submodule ℂ V} {U : Set H} {T : H → Module.End ℂ V}
namespace PositivityTheory.Sph
namespace Stab
theorem _root_.solution {s : V} (hgen : ∀ φ ∈ S, φ ∈ A ⊔ Submodule.span ℂ {z | ∃ h ∈ U, z = T h s}) {P : Submodule ℂ V}
    (h : Stab S A U T P) (hP : P ≠ S) : s ∉ P := by
  intro hs
  refine hP (le_antisymm h.2.1 fun φ hφ => (sup_le h.1 (Submodule.span_le.2 ?_)) (hgen φ hφ))
  rintro _ ⟨i, hi, rfl⟩
  exact h.2.2 i hi s hs
end Stab
end PositivityTheory.Sph
