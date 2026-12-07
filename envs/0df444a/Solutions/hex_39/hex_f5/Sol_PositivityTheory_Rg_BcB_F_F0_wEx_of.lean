-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F0.wEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:18.685652+00:00
-- url     : https://prove2.me/submissions/12b54503-e078-46d8-8e69-e22c0d926e10

import Definitions.hex_93.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameA
import Definitions.hex_be.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ReadLimit
import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_09.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_AllLeavesMono
import Theorems.hex_9b.hex_1f.Thm_PositivityTheory_Rg_BcB_F_F0_allLeaves_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F0
namespace PositivityTheory.Rg.BcB.F.F0
theorem _root_.solution (hJ : JoinType) : WEx := by
  intro hR E _ _ _ n μ e lam C A
  let Ω : ∀ M : ℕ, Set (Submodule ℂ (Kinf E M → ℂ)) := fun M =>
    ⋃ i : C.ι, (xΩ₁ hR E _ _ (A i).Ma (A i).Mb M ∪ xΩ₂ hR E _ _ (A i).Ma (A i).Mb M)
  have hx := (hR E).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hK : KTypes E Ω := by
    intro M
    refine ⟨Set.finite_iUnion fun i =>
      ((hx _ _ (A i).Ma (A i).Mb).2.2.1 M).1.union ((hx _ _ (A i).Ma (A i).Mb).2.2.2.1 M).1, ?_⟩
    intro W' hW'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hW'
    rcases hi with h | h
    · exact ((hx _ _ (A i).Ma (A i).Mb).2.2.1 M).2 W' h
    · exact ((hx _ _ (A i).Ma (A i).Mb).2.2.2.1 M).2 W' h
  obtain ⟨W, hW, hj⟩ := hJ E n μ Ω hK
  refine ⟨W, hW, fun i s₁ s₂ Pa Pb D hc h₁ h₂ =>
    hj (C.a i) (n - C.a i) (Nat.add_sub_of_le (C.le i)) s₁ s₂ Pa Pb D hc ?_ ?_⟩
  · exact allLeaves_mono (fun M V hv => hv.elim Or.inl fun ⟨K', W', hW', ht⟩ =>
      Or.inr ⟨K', W', Set.mem_iUnion.2 ⟨i, Or.inl hW'⟩, ht⟩) s₁ h₁
  · exact allLeaves_mono (fun M V hv => hv.elim Or.inl fun ⟨K', W', hW', ht⟩ =>
      Or.inr ⟨K', W', Set.mem_iUnion.2 ⟨i, Or.inr hW'⟩, ht⟩) s₂ h₂
end PositivityTheory.Rg.BcB.F.F0
