-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.domLE_iwasawaExponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:27:00.726183+00:00
-- url     : https://prove2.me/submissions/b54d992b-cdd5-4b3e-bf5f-3f513560cd93

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_6c.hex_9b.Thm_GroundTheory_Automorphic_Spherical_sum_iwasawaExponent
import Theorems.hex_0a.hex_03.Thm_GroundTheory_Automorphic_Spherical_tailSum_le_iwasawaExponent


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
theorem _root_.solution {ν : Fin n → ℤ} (hν : Cartan.IsDominant ν) {g : GL (Fin n) F}
    (hg : g ∈ DoubleCoset.doubleCoset (Cartan.diagPow F n ν)
      (integralGL F n : Set (GL (Fin n) F)) (integralGL F n)) :
    DomLE (iwasawaExponent F n g) ν :=
  ⟨fun _ hm => tailSum_le_iwasawaExponent hν hg hm, sum_iwasawaExponent hg⟩
end GroundTheory.Automorphic.Spherical
