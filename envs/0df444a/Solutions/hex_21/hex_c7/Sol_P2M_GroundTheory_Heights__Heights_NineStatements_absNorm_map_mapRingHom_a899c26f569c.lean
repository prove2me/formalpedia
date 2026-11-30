-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_absNorm_map_mapRingHom_a899c26f569c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:54:39.646757+00:00
-- url     : https://prove2.me/submissions/ebe58e9f-20f8-49fd-89bd-78cb1a04dce6

import Mathlib
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
import Definitions.hex_fa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
variable {Em K : Type} [Field Em] [NumberField Em] [Field K] [NumberField K] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution (s : Em →+* K) (b : Ideal (𝓞 Em)) :
    letI : Algebra Em K := s.toAlgebra
    Ideal.absNorm (b.map (RingOfIntegers.mapRingHom s)) = Ideal.absNorm b ^ Module.finrank Em K := by
  let _ : Algebra Em K := s.toAlgebra
  have h1 : RingOfIntegers.mapRingHom s = algebraMap (𝓞 Em) (𝓞 K) := rfl
  have h3 : Module.finrank (𝓞 Em) (𝓞 K) = Module.finrank Em K :=
    (IsFractionRing.finrank_eq (𝓞 Em) Em (𝓞 K) K).symm
  rw [h1, Ideal.absNorm_algebraMap, h3]
end GroundTheory.Heights₂.Heights.NineStatements
