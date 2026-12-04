-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipGL__679a76cf7555
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:18:21.818651+00:00
-- url     : https://prove2.me/submissions/96901828-7516-4472-9e76-a95904f32b22

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
import Theorems.hex_96.hex_7c.Thm_P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipMatrix__04443b48d5a7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {r : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] : Continuous (unipGL : (UPos n r → R) → GL (Fin n) R) :=
  Units.continuous_iff.2 ⟨continuous_unipMatrix', continuous_unipMatrix'.comp continuous_neg⟩
end GroundTheory.Automorphic.CuspidalSpectrum
