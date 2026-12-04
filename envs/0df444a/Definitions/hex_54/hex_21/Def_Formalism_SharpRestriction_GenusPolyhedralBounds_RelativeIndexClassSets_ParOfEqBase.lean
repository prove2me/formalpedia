-- Prove2me | Definitions.hex_54.hex_21.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ParOfEqBase
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ParOfEqBase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T19:09:10.70067+00:00
-- url     : https://prove2.me/theorems/5421438e-f0f4-589c-8998-5c5a80743b29
-- title:
--   Par Of Eq Base
-- statement:
--   Definitions and structural lemmas for Par Of Eq Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ParOfEqBase.lean

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_63.hex_67.Def_Formalism_SharpRestriction_InertJacobiLevels_WeightedTrivialDatumMetricLatticeTrivial
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab
open scoped TensorProduct
section HostC
variable {R : Ranks} (H : Host R) (T0 : ℕ) [hT0 : Fact T0.Prime] (pz0 : 𝓞 H.E)
  (hpz0 : (pz0 : H.E) * H.conj (pz0 : H.E) = (T0 : H.E))
def latOfBase (T : ℕ) (pz : 𝓞 H.E) (a : Fin 2 → H.E)
    (S : (letI := H.cmStar; parOf (hostSpacesOfNorm H T0 pz0 hpz0) H.g T pz a).Splits)
    [Finite ((letI := H.cmStar; parOf (hostSpacesOfNorm H T0 pz0 hpz0) H.g T pz a).Cls S)] (d : ℕ) (hd : 0 < d) :
    letI := H.cmStar
    ∀ i, (clsPkg ((parOf (hostSpacesOfNorm H T0 pz0 hpz0) H.g T pz a).Cls S) d hd).cls i →
      Submodule (𝓞 H.E) ((hostSpacesOfNorm H T0 pz0 hpz0).X i).V :=
  letI := H.cmStar
  fun i => match i with
  | 0 => fun c => latBack (hostSpacesOfNorm H T0 pz0 hpz0)
      (CS.globLat ((Quotient.out c : (parOf (hostSpacesOfNorm H T0 pz0 hpz0) H.g T pz a).GA) :
        GL (Fin R.k) (H.E ⊗[H.F] FiniteAdeleRing (𝓞 H.F) H.F)) (parOf (hostSpacesOfNorm H T0 pz0 hpz0) H.g T pz a).Lb)
  | _ + 1 => fun c => Empty.elim c
end HostC
end Formalism.MainNotions.Gaps.LG
end


