-- Prove2me | Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
-- name    : GroundTheory_AutomorphicForms_MacdonaldFormula
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:33:52.131419+00:00
-- url     : https://prove2.me/theorems/7f1d5e8b-160c-5e5b-b5df-b97b4d0651fa
-- title:
--   Macdonald Formula
-- statement:
--   Definitions and structural lemmas for Macdonald Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldFormula.lean

import Mathlib
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
def vWeight (t : ℂ) (l : Fin n → ℤ) : ℂ :=
  ∏ a ∈ Finset.univ.image l, vPoly (Finset.univ.filter fun i => l i = a).card t
def hallLittlewoodP (t : ℂ) (l : Fin n → ℤ) : LaurentRing n := (vWeight t l)⁻¹ • hlR t l
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
end Spherical
end GroundTheory.Automorphic


