-- Prove2me | Definitions.hex_df.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization
-- name    : Development_EtaleCohomology_EtaleSheaves_IntegralNormalization
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:29.901931+00:00
-- url     : https://prove2.me/theorems/dfbbbeba-7970-541d-9d30-0afb94665d43
-- title:
--   Integral Normalization
-- statement:
--   Definitions and structural lemmas for Integral Normalization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization.lean

import Definitions.hex_63.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_ChowCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
namespace LateralTheory.E.NormPf
def OpenNbhdIC : Prop := ∀ {Z : Scheme.{0}} (U : Z.Opens), AICSch Z → (U : Set Z).Nonempty → AICSch U.toScheme
def FFAlg : Prop := ∀ {Z : Scheme.{0}} [IsIntegral Z], AICSch Z → IsAlgClosed Z.functionField
def NormAIC : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] {W : Scheme.{0}} (g : Spec (CommRingCat.of K) ⟶ W)
  [QuasiCompact g] [QuasiSeparated g], AICSch g.normalization
end LateralTheory.E.NormPf
end


