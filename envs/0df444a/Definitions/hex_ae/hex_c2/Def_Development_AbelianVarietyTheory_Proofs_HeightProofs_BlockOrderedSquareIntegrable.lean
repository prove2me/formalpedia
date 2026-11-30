-- Prove2me | Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:06:38.409378+00:00
-- url     : https://prove2.me/theorems/aec2defe-1e9b-5616-9744-37b1eeafe351
-- title:
--   Block Ordered Square Integrable
-- statement:
--   Definitions and structural lemmas for Block Ordered Square Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/BlockOrderedSquareIntegrable.lean

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_RealPar_BlockOrd_cov_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.RealPar.SqInt
variable {p q n : ℕ}
def reixHom {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (e : a ≃ b) :
    Matrix a a ℂ →* Matrix b b ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).toMulEquiv.toMonoidHom
def covU {e : Ix p q ≃ Fin n} {ε : Fin n → Bool} (h : BlockOrd e ε) (T : GrpData p q) : T.G →* Formalism.REAL.UJ ε :=
  ((Units.map (reixHom e)).comp T.cov).codRestrict (Formalism.REAL.UJ ε) fun x => h.cov_mem T x
end GlobalTheory.RealPar.SqInt
end


