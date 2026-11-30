-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.DomLE.ell_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:27:17.404972+00:00
-- url     : https://prove2.me/submissions/2cc8630c-57b3-4ec1-8dd5-f376aa021e5d

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
namespace DomLE
theorem _root_.solution {l ν : Fin n → ℤ} (h : DomLE l ν) : ell ν ≤ ell l :=
  Finset.sum_le_sum fun _ _ => h.1 _ _
end DomLE
end GroundTheory.Automorphic.Spherical
