-- Prove2me | Definitions.hex_5d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:50:53.388906+00:00
-- url     : https://prove2.me/theorems/5dc50be9-6d0d-5c52-8c0f-58097591ef0a
-- title:
--   Continuous Sec
-- statement:
--   Definitions and structural lemmas for Continuous Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology
open scoped Pointwise
noncomputable section
namespace GlobalTheory.SectionProjectionFormula
variable {ι : Type} [Fintype ι] {A : Type} {B : ι → Type} {G : Type}
  [Group G] [Group A] [∀ i, Group (B i)]
def secB (jB : (i : ι) → B i → G) (b : (i : ι) → B i) : G :=
  ((Finset.univ : Finset ι).toList.map (fun i => jB i (b i))).prod
def sec (jA : A → G) (jB : (i : ι) → B i → G) (y : A × ((i : ι) → B i)) : G :=
  jA y.1 * secB jB y.2
def proj (πA : G →* A) (πB : (i : ι) → G →* B i) : G →* A × ((i : ι) → B i) :=
  πA.prod (Pi.monoidHom πB)
end GlobalTheory.SectionProjectionFormula
end


