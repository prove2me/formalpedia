-- Prove2me | Definitions.hex_28.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimSegreLift
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimSegreLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:50:23.502579+00:00
-- url     : https://prove2.me/theorems/28b6d247-955a-5772-b04c-309af7cb598f
-- title:
--   Ring Krull Dim Segre Lift
-- statement:
--   Definitions and structural lemmas for Ring Krull Dim Segre Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimSegreLift.lean

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsRelevant)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type}
abbrev segreLiftAlgebra (W : Ideal (MRing ι F)) :
    Algebra (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W)) (Polynomial (MRing ι F ⧸ W)) :=
  RingHom.toAlgebra' (Ideal.kerLiftAlg (segreLiftMap ι F W)).toRingHom
    fun c x => mul_comm ((Ideal.kerLiftAlg (segreLiftMap ι F W)).toRingHom c) x
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


