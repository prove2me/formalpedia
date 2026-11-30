-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.pull_isFrameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:17:32.79241+00:00
-- url     : https://prove2.me/submissions/f34a184a-1c35-41d5-a3fa-8efc96be4319

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {X X' : Scheme.{0}} {Ω Ω' E F : Type} [Field Ω] [Field Ω'] [AddCommGroup E] [Module Ω E] [AddCommGroup F]
  [Module Ω' F] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'}
  {j : E →+ F}
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution (hd : Dominates ξ' ξ f i) (hj : IsExtOver i j) {L : Lat ξ E} {r : ℕ} {b : Fin r → E}
    (p' : Cpt ξ') (hp : genPt ξ ⤳ f p'.1) (hb : L.IsFrameAt b ⟨f p'.1, hp⟩) :
    (L.pull ξ' f j).IsFrameAt (fun k => j (b k)) p' := by
  obtain ⟨hp2, hreg, -⟩ := RegAtDom.regAt_dominates X Ω ξ X' Ω' ξ' f i hd p'
  refine ⟨hj.2 r b hb.1, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨h, e, he, rfl⟩
    have he' : e ∈ L ⟨f p'.1, hp⟩ := he
    rw [hb.2] at he'
    clear he
    show j e ∈ Submodule.span (regAt ξ' p') (Set.range fun k => j (b k))
    induction he' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have : j (a • x) = (⟨i a, hreg a a.2⟩ : regAt ξ' p') • j x := hj.1 (a : Ω) x
      rw [this]
      exact Submodule.smul_mem _ _ hx
  · rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span ⟨hp, b k, ?_, rfl⟩
    rw [hb.2]
    exact Submodule.subset_span ⟨k, rfl⟩
end GlobalTheory.CompanionTheory.Ar.FlagPull
