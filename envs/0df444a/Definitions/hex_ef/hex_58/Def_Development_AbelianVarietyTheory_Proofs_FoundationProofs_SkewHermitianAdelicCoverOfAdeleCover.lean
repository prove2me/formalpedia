-- Prove2me | Definitions.hex_ef.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SkewHermitianAdelicCoverOfAdeleCover
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SkewHermitianAdelicCoverOfAdeleCover
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:11:35.018761+00:00
-- url     : https://prove2.me/theorems/ef589581-d782-5ae5-966f-8aa1768ddda7
-- title:
--   Skew Hermitian Adelic Cover Of Adele Cover
-- statement:
--   Definitions and structural lemmas for Skew Hermitian Adelic Cover Of Adele Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SkewHermitianAdelicCoverOfAdeleCover.lean

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.Eis.Conv
noncomputable section
namespace GlobalTheory.Eis.Conv.CovSkew
section
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
def psi (δ : E) (a a' : R) : R ⊗[F] E := (a - a') • (1 : R ⊗[F] E) + (a + a') • ((1 : R) ⊗ₜ[F] δ)
end
end GlobalTheory.Eis.Conv.CovSkew
end


