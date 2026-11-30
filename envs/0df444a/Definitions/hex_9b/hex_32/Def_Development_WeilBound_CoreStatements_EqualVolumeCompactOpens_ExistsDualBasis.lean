-- Prove2me | Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
-- name    : Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:09:13.315126+00:00
-- url     : https://prove2.me/theorems/9b3274c5-44f1-404e-bb19-fb9ec348545d
-- title:
--   Exists Dual Basis
-- statement:
--   Definitions and structural lemmas for Exists Dual Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/ExistsDualBasis.lean

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
section coord
variable (l : (Fin N → E) →ₗ[F] F) (R : Type) [CommRing R] [Algebra F R]
def coordR (y : Fin N → R ⊗[F] E) : R :=
  ∑ i, TensorProduct.rid F R (LinearMap.lTensor R (l ∘ₗ LinearMap.single F (fun _ => E) i) (y i))
variable {R}
end coord
end PositivityTheory.EqVol


