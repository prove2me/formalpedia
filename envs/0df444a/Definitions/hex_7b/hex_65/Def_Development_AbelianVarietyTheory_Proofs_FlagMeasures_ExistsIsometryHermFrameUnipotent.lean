-- Prove2me | Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:33:34.265696+00:00
-- url     : https://prove2.me/theorems/7b659c32-2db0-4be0-ae3b-377f680fa952
-- title:
--   Exists Isometry Herm Frame Unipotent
-- statement:
--   Definitions and structural lemmas for Exists Isometry Herm Frame Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometryHermFrameUnipotent.lean

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open scoped BigOperators
namespace GlobalTheory.RatIsoFrame
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (H : Formalism.HermitianLatticeCounting.S6.HermSpace K V) {r : ℕ}
def bl (y : V) : V →ₗ[K] K := H.B.flip y
def crd (e f : Fin r → V) (z : V) (g h : Fin r → V) (t : V) : V →ₗ[K] V :=
  ∑ a, (bl H (f a)).smulRight (g a) + ∑ a, (bl H (e a)).smulRight (h a) +
    ((H.B z z)⁻¹ • bl H z).smulRight t
def nil (e f : Fin r → V) : V →ₗ[K] V := LinearMap.id - ∑ b, (bl H (f b)).smulRight (e b)
def rmap (e f : Fin r → V) (z : V) (e' f' : Fin r → V) (z' : V) : V →ₗ[K] V :=
  crd H e' f' z' e f z + nil H e f ∘ₗ (LinearMap.id - crd H e' f' z' e' f' z')
end GlobalTheory.RatIsoFrame


