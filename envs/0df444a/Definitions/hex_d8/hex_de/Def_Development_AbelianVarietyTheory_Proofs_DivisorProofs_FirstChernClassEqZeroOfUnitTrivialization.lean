-- Prove2me | Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassEqZeroOfUnitTrivialization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassEqZeroOfUnitTrivialization
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:50:06.833992+00:00
-- url     : https://prove2.me/theorems/d8de8982-c4bf-5c0b-a4c7-d368bd9d6f9a
-- title:
--   First Chern Class Eq Zero Of Unit Trivialization
-- statement:
--   Definitions and structural lemmas for First Chern Class Eq Zero Of Unit Trivialization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernClassEqZeroOfUnitTrivialization.lean

import Mathlib
import Definitions.hex_c3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondInclusionProjection
import Definitions.hex_16.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.PStep
noncomputable section
namespace GlobalTheory.EtC.ChartChern
open CochainComplex CochainComplex.HomComplex GlobalTheory.EtC.ClsSpec GlobalTheory.EtC.ChernSpec
set_option backward.isDefEq.respectTransparency false
def vtx {N : ℕ} {U : Scheme.{0}} (x : Sx (ofCat (tuCat (N + 1) (lastU N) (lastU_map N))) 0 U) :
    TU (N + 1) (lastU N) Γ(U, ⊤) :=
  (show ComposableArrows (TU (N + 1) (lastU N) Γ(U, ⊤)) 0 from x).obj 0
def lastUnit {N : ℕ} {U : Scheme.{0}} (x : Sx (ofCat (tuCat (N + 1) (lastU N) (lastU_map N))) 0 U) : (Γ(U, ⊤))ˣ :=
  (vtx x).2.unit
end GlobalTheory.EtC.ChartChern
end


