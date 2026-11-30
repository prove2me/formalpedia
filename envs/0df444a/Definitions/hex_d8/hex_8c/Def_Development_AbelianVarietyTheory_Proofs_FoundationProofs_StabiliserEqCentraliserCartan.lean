-- Prove2me | Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:22.226147+00:00
-- url     : https://prove2.me/theorems/d88c24cb-2539-56b7-8475-7559fcd35de1
-- title:
--   Stabiliser Eq Centraliser Cartan
-- statement:
--   Definitions and structural lemmas for Stabiliser Eq Centraliser Cartan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.IndefR.Datum (IsCartanInv InfFam compAt)
open Formalism.MainNotions.StandardLattice (infMat)
section Complex
variable {n : ℕ} {G b c d : Matrix (Fin n) (Fin n) ℂ}
end Complex
section Place
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {w : InfinitePlace F}
end Place
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def frameInv (θ : InfFam D) (V : HSp D) (a : GL (Fin V.rank) (AE D)) (τ : D.what₂.Tau) :
    Matrix (Fin V.rank) (Fin V.rank) ℂ :=
  compAt θ τ a.1 * (compAt θ τ a.1)ᴴ * gramAt D V τ
variable {θ : InfFam D}
variable {V : HSp D} {a : GL (Fin V.rank) (AE D)}
end GlobalTheory.Doubling
end


