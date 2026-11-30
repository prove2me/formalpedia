-- Prove2me | Definitions.hex_25.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaEigenspaceMapping
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaEigenspaceMapping
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T17:33:04.032106+00:00
-- url     : https://prove2.me/theorems/25d1e044-ef38-417c-adfe-024752ff29a0
-- title:
--   Theta Eigenspace Mapping
-- statement:
--   Definitions and structural lemmas for Theta Eigenspace Mapping, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/ThetaEigenspaceMapping.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.N
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceMapping
def ThetaPMapsEigenspaceInto {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
    (A : NAut N) : Prop :=
  ∀ (i : N.Loc) (x : N.X i), x ∈ ZgoodN N A i →
    ∀ Sig : List (Formalism.BasicNotions.Part A.CG), HasParamX N A i x Sig →
      ∀ F ∈ eigC N A i x, what₂.thetaP (N.mu i) (N.j i) F ∈ MjSig N A i Sig
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaEigenspaceMapping


