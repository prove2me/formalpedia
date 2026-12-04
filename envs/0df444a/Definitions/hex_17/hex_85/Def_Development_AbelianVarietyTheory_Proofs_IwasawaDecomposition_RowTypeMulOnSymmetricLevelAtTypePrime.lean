-- Prove2me | Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:58:22.393852+00:00
-- url     : https://prove2.me/theorems/178544c2-d91e-562f-9202-121651711d3e
-- title:
--   Row Type Mul On Symmetric Level At Type Prime
-- statement:
--   Definitions and structural lemmas for Row Type Mul On Symmetric Level At Type Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
namespace GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
section Comb
variable {κ : Type} [CommRing κ]
end Comb
section Main
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
def co (q k₀ n c : ℕ) (v : Sp E (n + c)) (p : ℕ) : E :=
  ((q : E) ^ scE n (fun i => i + 1) (fIdx k₀ c n p))⁻¹ * atN v (fIdx k₀ c n p)
end Main
end GlobalTheory.SymLevelMul
end


