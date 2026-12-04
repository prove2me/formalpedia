-- Prove2me | solution 1 for GlobalTheory.LocOver.GlobOver.img_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:14:40.335519+00:00
-- url     : https://prove2.me/submissions/2e8cd43b-1237-4c70-982c-e83febabcb9b

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_b0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalFramePairsDifferIsometryUnitriangularStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitRepsOver
import Definitions.hex_a6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermLiesOverLocalDatumAfterIsometry
import Theorems.hex_0a.hex_14.Thm_GlobalTheory_LocOver_GlobOver_mem_img
import Theorems.hex_d1.hex_3f.Thm_GlobalTheory_LocOver_GlobOver_span_map_le
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3f.hex_9d.Thm_GlobalTheory_LocOver_TermOver_mem_img
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.GlobOver
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace GlobalTheory.LocOver.GlobOver
theorem _root_.solution (H : HermSp M V) {g : V ≃ₗ[E] V} (hg : IsUnitary H g)
    {Λ : Submodule M.L.O V} {r : ℕ} {f : Fin (r + 1) → V} {T : F} (hf : H.IsFrame Λ r f T) :
    H.IsFrame (img g Λ) r (fun b => g (f b)) T := by
  have hg' : ∀ x y, H.h (g x) (g y) = H.h x y := hg
  obtain ⟨⟨hmem, hli, hsp⟩, hiso, hzz, hT⟩ := hf
  refine ⟨⟨fun a => (mem_img g Λ _).2 ⟨f a, hmem a, rfl⟩, hli.map' _ g.ker, ?_⟩, ?_, ?_, hT⟩
  · intro x hx hxs
    obtain ⟨y, hy, rfl⟩ := (mem_img g Λ x).1 hx
    have hr : Set.range (fun b => g (f b)) = (g : V →ₗ[E] V) '' Set.range f :=
      Set.range_comp (⇑(g : V →ₗ[E] V)) f
    have hys : y ∈ Submodule.span E (Set.range f) := by
      rw [hr, Submodule.span_image, Submodule.mem_map] at hxs
      obtain ⟨z, hz, hzy⟩ := hxs
      rwa [← g.injective hzy]
    have h2 := span_map_le (M := M) g (Set.range f) y (hsp y hy hys)
    have hr' : Set.range (fun b => g (f b)) = (fun x => g x) '' Set.range f :=
      Set.range_comp (fun x => g x) f
    rw [hr']
    exact h2
  · intro a b hab
    rw [hg']
    exact hiso a b hab
  · rw [hg']
    exact hzz
end GlobalTheory.LocOver.GlobOver
