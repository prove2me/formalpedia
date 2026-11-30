-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCore.polyFam_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:13:54.485609+00:00
-- url     : https://prove2.me/submissions/03425b72-8efa-494c-9921-e65bb01ece8b

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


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
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
variable {G : Type} [Group G] [TopologicalSpace G] {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EisCore
theorem _root_.solution {π : G →* GL ι 𝔸[k]} (hπ : Continuous π) {Ψ : (ι → 𝔸[k]) → ℂ} {ω : HeckeCharacter k}
    {F : ℂ → GL ι 𝔸[k] → ℂ} (h : IsEpCont Ψ ω F) (D : GL ι 𝔸[k]) :
    PolyFam fun z g => F z (π g * D) := by
  have hc : Continuous fun g => π g * D := hπ.mul continuous_const
  refine ⟨fun g => h.entire _, ?_, fun a b C hC => ?_⟩
  · exact h.cont.comp (continuous_fst.prodMk (hc.comp continuous_snd))
  · obtain ⟨M, hM⟩ := h.strip a b _ (hC.image hc)
    exact ⟨M, fun z h1 h2 g hg => hM z h1 h2 _ (Set.mem_image_of_mem _ hg)⟩
end GlobalTheory.CompanionTheory.EisCore
