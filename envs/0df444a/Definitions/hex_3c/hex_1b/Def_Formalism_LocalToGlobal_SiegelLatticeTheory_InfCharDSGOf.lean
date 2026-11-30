-- Prove2me | Definitions.hex_3c.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_InfCharDSGOf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_InfCharDSGOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:15:26.135035+00:00
-- url     : https://prove2.me/theorems/3c1bfaca-ad75-57f8-a5ac-00228120c87d
-- title:
--   Inf Char DSGOf
-- statement:
--   Definitions and structural lemmas for Inf Char DSGOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/InfCharDSGOf.lean

import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Finset
open scoped InnerProductSpace ContDiff Convolution ComplexOrder
namespace Formalism.MainNotions.GapDS
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.S.UnitaryLevelOperators Formalism.QuantumDeterminants
def InfCharDSG : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsHCParam lam → Formalism.MainNotions.S.IsDS ε lam σ →
    ∀ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast ε lam h → thrX ε < h →
    ∀ v ∈ PI.PhMeasCore.smoothVecs (Formalism.REAL.Jm ε) σ, ∀ Y : ℂ,
      Formalism.L2.SG.LitS.actU ε σ (Formalism.REAL.qdet (Formalism.L2.SG.LitS.Egl n) (Y + ((n : ℂ) - 1) / 2)) v =
        Formalism.QuantumDeterminants.capP (fun s => (lam s : ℂ)) Y • v
end Formalism.MainNotions.GapDS


