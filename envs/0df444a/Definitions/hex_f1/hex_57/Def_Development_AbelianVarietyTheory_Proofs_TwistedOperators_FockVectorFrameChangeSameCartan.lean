-- Prove2me | Definitions.hex_f1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartan
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:49:49.553492+00:00
-- url     : https://prove2.me/theorems/f1573c6a-6d86-5b57-bce3-f347e81aa1fa
-- title:
--   Fock Vector Frame Change Same Cartan
-- statement:
--   Definitions and structural lemmas for Fock Vector Frame Change Same Cartan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorFrameChangeSameCartan.lean

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.FrameChange
variable {D : D7}
section Coef
variable {V W : HSp D}
def coef (A A' : Fr V) (B B' : Fr W) (v : FVar D W.rank V.rank) (p : Fin W.rank × Fin V.rank) : ℂ :=
  if B'.ε v.1 v.2.1 = A'.ε v.1 v.2.2 then
    (B.fr v.1 * (B'.fr v.1)⁻¹) p.1 v.2.1 * (A'.fr v.1 * (A.fr v.1)⁻¹) v.2.2 p.2
  else starRingEnd ℂ ((B.fr v.1 * (B'.fr v.1)⁻¹) p.1 v.2.1 * (A'.fr v.1 * (A.fr v.1)⁻¹) v.2.2 p.2)
def sub (A A' : Fr V) (B B' : Fr W) : PolF D W.rank V.rank →ₐ[ℂ] PolF D W.rank V.rank :=
  MvPolynomial.aeval fun v => ∑ p, coef A A' B B' v p • (MvPolynomial.X (v.1, p.1, p.2) : PolF D W.rank V.rank)
end Coef
end GlobalTheory.FrameChange
namespace GlobalTheory.FrameChange
variable {D : D7} {V W : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
end GlobalTheory.FrameChange
namespace GlobalTheory.FrameChange
variable {D : D7} {V W : HSp D}
end GlobalTheory.FrameChange
namespace GlobalTheory.FrameChange
end GlobalTheory.FrameChange
end


