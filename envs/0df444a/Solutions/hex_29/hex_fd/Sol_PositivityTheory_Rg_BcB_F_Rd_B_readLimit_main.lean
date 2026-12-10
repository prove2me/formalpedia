-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rd.B.readLimit_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T11:48:40.85228+00:00
-- url     : https://prove2.me/submissions/0f8dcc71-e8e0-497f-b7b2-42a892dc19bf

import Definitions.hex_be.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ReadLimit
import Definitions.hex_c8.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PackOf
import Definitions.hex_9c.hex_31.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_FaceMapCompSuccAboveCastSucc
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_d6.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbK
import Definitions.hex_42.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbC
import Definitions.hex_3d.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbConv
import Definitions.hex_6a.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbAlg
import Definitions.hex_5e.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GelfandValueContinuity_FinSt
import Definitions.hex_3b.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_Limitb
import Theorems.hex_eb.hex_fd.Thm_PositivityTheory_Rg_BcB_F_Rd_B_sup_one_ne_bot
import Theorems.hex_ff.hex_e8.Thm_PositivityTheory_Rg_BcB_F_Rd_B_kTypes_insert
import Theorems.hex_75.hex_de.Thm_PositivityTheory_Rg_BcB_F_Rd_B_blockOut_lim
import Theorems.hex_57.hex_f5.Thm_PositivityTheory_Rg_BcB_F_Rd_B_perK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.RgTw (Mat G)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.F.borelG PositivityTheory.Rg.BcB.F.borelF borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd PositivityTheory.Rg.BcB.F.Rd.B
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd
set_option maxHeartbeats 4000000
namespace PositivityTheory.Rg.BcB.F.Rd.B
theorem _root_.solution (hPack : Pack) (hEF : EFinal) (hAV : ActVal) (hFH : FinHecke) (hVC : ValCont) (hIC : InfConv)
    (hIL : InfLim) (hRE : ReproEx) (hBO : BlockOperatorsProductAdjoint) (hCM : ConvMulSt) (hFin : FinSt) (hReal : RealiseSt) : ReadLimit := by
  intro E _ _ _
  choose Wf₁ Wf₂ hWfd₁ hWfd₂ hP using fun a b (Ma : Mods E a) (Mb : Mods E b) => hPack E a b Ma Mb
  let V₁ : ∀ a b : ℕ, Mods E a → Mods E b → Submodule ℂ (Kinf E a → ℂ) := fun a b Ma Mb =>
    Wf₁ a b Ma Mb ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)}
  let V₂ : ∀ a b : ℕ, Mods E a → Mods E b → Submodule ℂ (Kinf E b → ℂ) := fun a b Ma Mb =>
    Wf₂ a b Ma Mb ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)}
  have hV₁ : ∀ a b Ma Mb, FiniteDimensional ℂ (V₁ a b Ma Mb) := fun a b Ma Mb => by
    haveI := hWfd₁ a b Ma Mb; exact Submodule.finiteDimensional_sup _ _
  have hV₂ : ∀ a b Ma Mb, FiniteDimensional ℂ (V₂ a b Ma Mb) := fun a b Ma Mb => by
    haveI := hWfd₂ a b Ma Mb; exact Submodule.finiteDimensional_sup _ _
  choose Ωf₁ Ωf₂ hΩ₁ hΩ₂ hEr using fun a b (Ma : Mods E a) (Mb : Mods E b) =>
    hEF E a b (V₁ a b Ma Mb) (V₂ a b Ma Mb) (hV₁ a b Ma Mb) (hV₂ a b Ma Mb)
  let Θf₁ : ∀ a b : ℕ, Mods E a → Mods E b → Subgroup (GL (Fin a) (Af E)) → Subgroup (GL (Fin b) (Af E)) → ∀ M : ℕ,
      Set (Subgroup (GL (Fin M) (Af E))) := fun a b Ma Mb K₁ K₂ =>
    if h : IsOpen (K₁ : Set (GL (Fin a) (Af E))) ∧ IsOpen (K₂ : Set (GL (Fin b) (Af E))) then
      (hEr a b Ma Mb K₁ K₂ h.1 h.2).choose else fun _ => ∅
  let Θf₂ : ∀ a b : ℕ, Mods E a → Mods E b → Subgroup (GL (Fin a) (Af E)) → Subgroup (GL (Fin b) (Af E)) → ∀ M : ℕ,
      Set (Subgroup (GL (Fin M) (Af E))) := fun a b Ma Mb K₁ K₂ =>
    if h : IsOpen (K₁ : Set (GL (Fin a) (Af E))) ∧ IsOpen (K₂ : Set (GL (Fin b) (Af E))) then
      (hEr a b Ma Mb K₁ K₂ h.1 h.2).choose_spec.choose else fun _ => ∅
  have hΘ₁ : ∀ a b Ma Mb (K₁ : Subgroup (GL (Fin a) (Af E))) (K₂ : Subgroup (GL (Fin b) (Af E)))
      (o₁ : IsOpen (K₁ : Set (GL (Fin a) (Af E)))) (o₂ : IsOpen (K₂ : Set (GL (Fin b) (Af E)))),
      Θf₁ a b Ma Mb K₁ K₂ = (hEr a b Ma Mb K₁ K₂ o₁ o₂).choose := fun a b Ma Mb K₁ K₂ o₁ o₂ => dif_pos ⟨o₁, o₂⟩
  have hΘ₂ : ∀ a b Ma Mb (K₁ : Subgroup (GL (Fin a) (Af E))) (K₂ : Subgroup (GL (Fin b) (Af E)))
      (o₁ : IsOpen (K₁ : Set (GL (Fin a) (Af E)))) (o₂ : IsOpen (K₂ : Set (GL (Fin b) (Af E)))),
      Θf₂ a b Ma Mb K₁ K₂ = (hEr a b Ma Mb K₁ K₂ o₁ o₂).choose_spec.choose := fun a b Ma Mb K₁ K₂ o₁ o₂ => dif_pos ⟨o₁, o₂⟩
  refine ⟨V₁, V₂, fun a b Ma Mb M => insert ⊥ (Ωf₁ a b Ma Mb M), fun a b Ma Mb M => insert ⊥ (Ωf₂ a b Ma Mb M),
    Θf₁, Θf₂, fun a b Ma Mb => ⟨hV₁ a b Ma Mb, hV₂ a b Ma Mb, kTypes_insert (hΩ₁ a b Ma Mb),
      kTypes_insert (hΩ₂ a b Ma Mb), fun M => ⟨⟨⊥, Set.mem_insert _ _⟩, ⟨⊥, Set.mem_insert _ _⟩⟩,
      sup_one_ne_bot _, sup_one_ne_bot _⟩, fun a b Ma Mb K₁ K₂ o₁ o₂ => ?_, ?_⟩
  · rw [hΘ₁ a b Ma Mb K₁ K₂ o₁ o₂, hΘ₂ a b Ma Mb K₁ K₂ o₁ o₂]
    exact ⟨(hEr a b Ma Mb K₁ K₂ o₁ o₂).choose_spec.choose_spec.1, (hEr a b Ma Mb K₁ K₂ o₁ o₂).choose_spec.choose_spec.2.1⟩
  intro B K₁ K₂ o₁ c₁ o₂ c₂ Γ _ g a₀ t₀ bump cK der X tX jX χ _hab hok htX hXe hjX ha₀ hbump _htype hka0 hkb0
    hcK hψ₀ hderA hderB hcomm hXc hXs hχn hχ0 hreg
  rw [hΘ₁ _ _ _ _ K₁ K₂ o₁ o₂, hΘ₂ _ _ _ _ K₁ K₂ o₁ o₂]
  have hEB := (hEr B.a B.b B.Ma B.Mb K₁ K₂ o₁ o₂).choose_spec.choose_spec.2.2
  have hK := perK hAV hBO hCM hFin hReal B (Wf₁ B.a B.b B.Ma B.Mb) (Wf₂ B.a B.b B.Ma B.Mb) K₁ K₂ o₁ c₁ o₂ c₂
    (hP B.a B.b B.Ma B.Mb) Γ g a₀ t₀ bump cK der X tX jX χ hok htX hXe hjX ha₀ hbump hka0 hkb0 hcK hψ₀ hderA hderB
    hcomm hXc hXs hχn hχ0
  exact blockOut_lim hFH hVC hIC hIL hRE hBO hFin B (Wf₁ B.a B.b B.Ma B.Mb) (V₁ B.a B.b B.Ma B.Mb)
    (Wf₂ B.a B.b B.Ma B.Mb) (V₂ B.a B.b B.Ma B.Mb) le_sup_left le_sup_left (Ωf₁ B.a B.b B.Ma B.Mb) (Ωf₂ B.a B.b B.Ma B.Mb)
    (fun M => insert ⊥ (Ωf₁ B.a B.b B.Ma B.Mb M)) (fun M => insert ⊥ (Ωf₂ B.a B.b B.Ma B.Mb M))
    (fun M => Set.subset_insert _ _) (fun M => Set.subset_insert _ _) K₁ K₂ _ _ o₁ c₁ o₂ c₂ hEB Γ g a₀ t₀ cK der X tX jX χ
    hok htX ha₀ hcK hψ₀ hχ0 hreg hK
end PositivityTheory.Rg.BcB.F.Rd.B
