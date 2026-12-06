-- Prove2me | Definitions.hex_d6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBlockBasisOrthogonal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBlockBasisOrthogonal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:50:45.742717+00:00
-- url     : https://prove2.me/theorems/d67f45d9-cbee-5b85-be86-c0b6c3b1dd33
-- title:
--   Symplectic Block Basis Orthogonal
-- statement:
--   Definitions and structural lemmas for Symplectic Block Basis Orthogonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticBlockBasisOrthogonal.lean

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
namespace GlobalTheory.ThKTorus.FrameCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThKTorus.FrameCoords
open GlobalTheory.ThKTorus.FrameCoords


