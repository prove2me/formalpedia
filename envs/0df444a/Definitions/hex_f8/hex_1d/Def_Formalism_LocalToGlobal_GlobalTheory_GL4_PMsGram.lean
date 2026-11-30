-- Prove2me | Definitions.hex_f8.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:57:38.219666+00:00
-- url     : https://prove2.me/theorems/f81d3a15-988b-5a1b-adca-7b360cc404b0
-- title:
--   PMs Gram
-- statement:
--   Definitions and structural lemmas for PMs Gram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsGram.lean

import Definitions.hex_e7.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
import Definitions.hex_04.hex_58.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FibreCardinalityOfModuliMap
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
section Gram
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def meanAbs (z : E) : ℝ := (∑ φ : E →+* ℂ, ‖φ z‖) / (Module.finrank ℚ E : ℝ)
def ShortFrame (S : HSpace E) (q : ℕ) (ρ : ℝ) : Prop :=
  ∀ L : Submodule (𝓞 E) S.V, Submodule.IsLattice E L → LatT S q L →
    ∃ b : Module.Basis (Fin S.rank) E S.V, (∀ c, b c ∈ L) ∧ ∀ c, meanAbs (S.hT (b c) (b c)) ≤ ρ
def CSAt (S : HSpace E) : Prop :=
  ∀ (φ : E →+* ℂ) (x y : S.V), ‖φ (S.hT x y)‖ ^ 2 ≤ ‖φ (S.hT x x)‖ * ‖φ (S.hT y y)‖
def CoordCount (S : HSpace E) (q : ℕ) (ρ B2 : ℝ) : Prop :=
  ∃ C : Matrix (Fin S.rank) (Fin S.rank) E → Finset (Submodule (𝓞 E) (Fin S.rank → E)),
    (∀ G, ((C G).card : ℝ) ≤ Real.exp B2) ∧
    ∀ (L : Submodule (𝓞 E) S.V) (b : Module.Basis (Fin S.rank) E S.V), Submodule.IsLattice E L → LatT S q L →
      (∀ c, b c ∈ L) → (∀ c, meanAbs (S.hT (b c) (b c)) ≤ ρ) → (keyOf S b L).2 ∈ C (keyOf S b L).1
end Gram
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


