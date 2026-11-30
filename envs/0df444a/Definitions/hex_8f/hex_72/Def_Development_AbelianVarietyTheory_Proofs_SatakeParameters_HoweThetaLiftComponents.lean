-- Prove2me | Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweThetaLiftComponents
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweThetaLiftComponents
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:02:12.882512+00:00
-- url     : https://prove2.me/theorems/8f72585e-88a8-48a7-9fe2-0ba6e0aafbee
-- title:
--   Howe Theta Lift Components
-- statement:
--   Definitions and structural lemmas for Howe Theta Lift Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweThetaLiftComponents.lean

import Mathlib
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_c4.hex_a3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaGramMatrix
import Definitions.hex_cf.hex_e4.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftUniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Proof.HoweThetaLiftComponents
open Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.ThetaExh
def HasComponent {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
    (i : N.Loc) (σ : what₂.FT) (P : A.AV i) : Prop :=
  ∃ f ∈ what₂.isot (N.j i) σ,
    what₂.thetaT (N.mu i) (N.j i) f ∉ ⨆ P', ⨆ _ : P' ≠ P, A.typeV i P'
def HoweComponent {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
    (i : N.Loc) : Prop :=
  ∀ σ P P', HasComponent N A i σ P → HasComponent N A i σ P' → P = P'
end GlobalTheory.Proof.HoweThetaLiftComponents


