-- Prove2me | Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
-- name    : GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:55.978595+00:00
-- url     : https://prove2.me/theorems/eea2e768-ca5c-48a1-9ffe-b68a1e0cf1b7
-- title:
--   Height
-- statement:
--   Definitions and structural lemmas for Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Height.lean

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
section Local
variable {E : Type*} [NormedField E] {n : ℕ}
def locHeight (g : GL (Fin n) E) : ℝ :=
  max 1 ((Finset.univ.sup fun p : Fin n × Fin n =>
    max ‖(g : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊
      ‖((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p.1 p.2‖₊ : ℝ≥0) : ℝ)
end Local
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
def height (g : AdelicGLn.AdelicGL K n) : ℝ :=
  (∏ w : InfinitePlace K, locHeight (infAt w g) ^ w.mult) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), locHeight (finAt v g)
variable (K n) in

def heightConst : ℝ := ∏ w : InfinitePlace K, (max 1 (n : ℝ)) ^ w.mult
end AutomorphicForm
end
end GroundTheory.Automorphic


