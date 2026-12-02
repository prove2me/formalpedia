-- Prove2me | Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:37:22.28701+00:00
-- url     : https://prove2.me/theorems/3412b1da-5048-5e4e-873c-f6ded7f31cbe
-- title:
--   Precomp
-- statement:
--   Definitions and structural lemmas for Precomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/Precomp.lean

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb
variable {K : Type} [CommRing K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
def CLiftK.precomp {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
    (Λ : CLiftK g D) (h : C' ⥤ C) : CLiftK (h ⋙ g) D where
  p c := Λ.p (h.obj c)
  hp c := Λ.hp (h.obj c)
  w φ := Λ.w (h.map φ)
  hw φ hh := Λ.hw (h.map φ) hh
def zK {C : Type 1} [Category.{0} C] {g : C ⥤ Thick (smFun X q)} {D : E.LineData X} (Λ : CLiftK g D) (s : ℕ) :
    CH.Cn (g ⋙ O (smFun X q)) 2 :=
  fun σ => (show (g.obj (σ.obj (Fin.last 2))).B from
    plogK (g.obj (σ.obj (Fin.last 2))).δ s ((Λ.r σ : (g.obj (σ.obj (Fin.last 2))).B) - 1))
def 𝒱D (D : E.LineData X) : Set X.Opens := {V | ∃ σ : (V : Scheme.{0}) ⟶ D.Y, σ ≫ D.f = V.ι}
end CrystallineSemistableComparison.Pb


