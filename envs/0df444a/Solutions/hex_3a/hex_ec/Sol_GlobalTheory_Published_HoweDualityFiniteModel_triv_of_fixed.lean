-- Prove2me | solution 1 for GlobalTheory.Published.HoweDualityFiniteModel.triv_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:31.887478+00:00
-- url     : https://prove2.me/submissions/d9a5766f-4077-41a9-9ae1-69786fdd3d6f

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_87.hex_51.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclRankZeroRight
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.HoweDualityFiniteModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
open scoped TensorProduct
variable {G H Y V T : Type} [Group G] [Group H] [TopologicalSpace Y] [AddCommGroup V] [Module ℂ V] [AddCommGroup T]
  [Module ℂ T]
namespace GlobalTheory.Published.HoweDualityFiniteModel
theorem _root_.solution (π : Representation ℂ G V) (hπ : π.IsIrreducible) (v : V) (hv : v ≠ 0) (h : ∀ g, π g v = v) :
    Module.finrank ℂ V = 1 ∧ ∀ g w, π g w = w := by
  let N : Subrepresentation π := ⟨ℂ ∙ v, fun g w hw => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, h]; exact hw⟩
  have hN : N = ⊤ := (eq_bot_or_eq_top N).resolve_left fun e => hv (by
    have : v ∈ N.toSubmodule := Submodule.mem_span_singleton_self v
    rw [e] at this; exact this)
  have hs : ∀ w, ∃ a : ℂ, a • v = w := fun w => Submodule.mem_span_singleton.1 (by
    show w ∈ N.toSubmodule
    rw [hN]; trivial)
  exact ⟨(finrank_eq_one_iff_of_nonzero' v hv).2 hs, fun g w => by obtain ⟨a, rfl⟩ := hs w; rw [map_smul, h]⟩
end GlobalTheory.Published.HoweDualityFiniteModel
