-- Prove2me | Definitions.hex_3e.hex_9c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtC
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtC
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:03:33.581426+00:00
-- url     : https://prove2.me/theorems/3e9cd7a7-3aaf-4270-a2ae-092a38a8fa56
-- title:
--   LPos Ext C
-- statement:
--   Definitions and structural lemmas for LPos Ext C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LPosExtC.lean

import Definitions.hex_13.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtA
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory CompactlySupported
namespace PositivityTheory.Rg.Rsw.L.LPosExt
variable {X : Type} [TopologicalSpace X]
def AR (A : Submodule ℂ (X → ℂ)) : Submodule ℝ (X → ℂ) where
  carrier := {f | f ∈ A ∧ ∀ x, (f x).im = 0}
  add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨A.add_mem ha hb, fun x => by simp [ha' x, hb' x]⟩
  zero_mem' := ⟨A.zero_mem, fun x => by simp⟩
  smul_mem' c f := fun ⟨hf, hf'⟩ => ⟨by
      have : c • f = (c : ℂ) • f := by ext x; simp [Complex.real_smul]
      rw [this]; exact A.smul_mem _ hf, fun x => by simp [hf' x]⟩
def reC (A : Submodule ℂ (X → ℂ)) (hA : ∀ f ∈ A, Continuous f ∧ HasCompactSupport f) :
    AR A →ₗ[ℝ] C_c(X, ℝ) where
  toFun f := ⟨⟨fun x => (f.1 x).re, Complex.continuous_re.comp (hA _ f.2.1).1⟩,
    (hA _ f.2.1).2.comp_left Complex.zero_re⟩
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp
def reL (A : Submodule ℂ (X → ℂ)) (L : A →ₗ[ℂ] ℂ) : AR A →ₗ[ℝ] ℝ where
  toFun f := (L ⟨f.1, f.2.1⟩).re
  map_add' f g := by
    have : (⟨(f + g).1, (f + g).2.1⟩ : A) = ⟨f.1, f.2.1⟩ + ⟨g.1, g.2.1⟩ := rfl
    simp only [this, map_add, Complex.add_re]
  map_smul' c f := by
    have : (⟨(c • f).1, (c • f).2.1⟩ : A) = (c : ℂ) • ⟨f.1, f.2.1⟩ := by
      apply Subtype.ext; ext x; simp [Complex.real_smul]
    simp only [this, map_smul, smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply]
end PositivityTheory.Rg.Rsw.L.LPosExt


