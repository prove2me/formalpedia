-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.ChartFrame.exists_dual_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:49:54.878171+00:00
-- url     : https://prove2.me/submissions/33ed84a4-3b16-4f59-8cab-e0ec7453458d

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f8.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedFrameInChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.ChartFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.ChartFrame
theorem _root_.solution {E : Type} [AddCommGroup E] [Module Ω E] {r : ℕ} {β : Fin r → E}
    (hβ : LinearIndependent Ω β) :
    ∃ w : Fin r → Module.Dual Ω E, ∀ l l', w l (β l') = (1 : Matrix (Fin r) (Fin r) Ω) l l' := by
  classical
  have hext : ∀ l : Fin r, ∃ g : Module.Dual Ω E,
      g.comp (Submodule.span Ω (Set.range β)).subtype = (Module.Basis.span hβ).coord l :=
    fun l => LinearMap.exists_extend ((Module.Basis.span hβ).coord l)
  choose w hw using hext
  refine ⟨w, fun l l' => ?_⟩
  have h1 : w l (β l') = (Module.Basis.span hβ).coord l (Module.Basis.span hβ l') := by
    rw [← hw l, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  rcases eq_or_ne l l' with rfl | hne
  · simp
  · simp [hne, hne.symm]
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.ChartFrame
