-- Prove2me | Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:12:17.20234+00:00
-- url     : https://prove2.me/theorems/ad0300c8-a988-5ede-b728-75b97e569d76
-- title:
--   Unitary Stabilizer Anisotropic Vector Equiv Complemen
-- statement:
--   Definitions and structural lemmas for Unitary Stabilizer Anisotropic Vector Equiv Complemen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerAnisotropicVectorEquivComplemen.lean

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.FrameStep
open Formalism.UG (cT cT_mul cT_one UJ)
section Abstract
variable {A : Type} [CommRing A] (s : A →+* A) {m n : Type} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]
end Abstract
section Field
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
end Field
end GlobalTheory.FrameStep


