-- Prove2me | Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:22:04.374925+00:00
-- url     : https://prove2.me/theorems/336522a3-5057-5244-8e88-18f0e5c1eec3
-- title:
--   Exists Cocycle Solution Conv
-- statement:
--   Definitions and structural lemmas for Exists Cocycle Solution Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCocycleSolutionConv.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
section Block
variable {R S κ : Type} [CommRing R] [CommRing S] [Fintype κ] [DecidableEq κ]
def blk (A : Matrix κ κ R) (u : κ → R) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
  Matrix.fromBlocks A (Matrix.of fun i _ => u i) 0 1
end Block
variable {l : ℕ} [hl : Fact l.Prime] {LL : FinExt l}
def Bded (a : (↥LL.1)⟦X⟧) : Prop := ∀ r : ℝ, 0 < r → r < 1 → ∃ c, Bd r c a
end GlobalTheory.NL.WCont
namespace GlobalTheory.NL
open WCont GlobalTheory.HWL.InvCont
end GlobalTheory.NL


