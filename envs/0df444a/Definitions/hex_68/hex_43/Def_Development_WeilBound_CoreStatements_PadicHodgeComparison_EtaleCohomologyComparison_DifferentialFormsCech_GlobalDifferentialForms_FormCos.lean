-- Prove2me | Definitions.hex_68.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_FormCos
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_FormCos
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:13:39.335979+00:00
-- url     : https://prove2.me/theorems/6843d578-5532-548a-801c-5e55b9e5624d
-- title:
--   Form Cos
-- statement:
--   Definitions and structural lemmas for Form Cos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/GlobalDifferentialForms/FormCos.lean

import Mathlib
import Definitions.hex_45.hex_e2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HodgeC
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Om.Glob
section
variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
def formCos {ι : Type} (U : ι → X.Opens) (a : ℕ) : Cos.{0} K where
  X n := ∀ i : Fin (n + 1) → ι, OmU q (capO U i) a
  δ n k := LinearMap.pi fun i => (formRes q (capO_comp U i k.succAbove) a).comp (LinearMap.proj (i ∘ k.succAbove))
  rel n j i x := by
    funext t
    have e : (t ∘ (j.succAbove i).succAbove) ∘ (i.predAbove j).succAbove = (t ∘ j.succAbove) ∘ i.succAbove :=
      funext fun k => congrArg t (Fin.succAbove_succAbove_succAbove_predAbove j i k)
    have key : ∀ (b b' : Fin (n + 1) → ι) (hb : b = b') (h : capO U t ≤ capO U b) (h' : capO U t ≤ capO U b'),
        formRes q h a (x b) = formRes q h' a (x b') := by
      intro b b' hb h h'
      subst hb
      rfl
    change formRes q _ a (formRes q _ a (x _)) = formRes q _ a (formRes q _ a (x _))
    rw [formRes_formRes, formRes_formRes]
    exact key _ _ e _ _
abbrev KC (U : Cov q) (a : ℕ) : ObjectProperty (Thick (smFun X q)) := KS q (a + 1) (Set.range U.U)
abbrev Fk (U : Cov q) (a : ℕ) : (KC q U a).FullSubcategory ⥤ ModuleCat.{0} K := (KC q U a).ι ⋙ HT.grT (smFun X q) a
def Vk (U : Cov q) (a : ℕ) (α : U.ι) : ObjectProperty (KC q U a).FullSubcategory :=
  fun T => InU (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) (U.U α) T.obj
end
end CrystallineSemistableComparison.Om.Glob


