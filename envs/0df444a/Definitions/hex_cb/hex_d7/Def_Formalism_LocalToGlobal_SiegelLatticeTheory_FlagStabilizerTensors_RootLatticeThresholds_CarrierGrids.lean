-- Prove2me | Definitions.hex_cb.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierGrids
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierGrids
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:20:09.176086+00:00
-- url     : https://prove2.me/theorems/cbd772d1-f91e-4e4e-b085-61c2193b083f
-- title:
--   Carrier Grids
-- statement:
--   Definitions and structural lemmas for Carrier Grids, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierGrids.lean

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
namespace Formalism.L2.SG.Pf.CarrierSz
section GridsCh
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz
def gridCh (c : Cfg) (l N R : ℕ) (a : ℕ) : Finset ℝ :=
  if 1 ≤ a ∧ a ≤ N then
    (Finset.Icc 1 (max 1 R)).biUnion fun n => Finset.univ.image
      (Formalism.SA.C.chebPt (C.gridL (5 / 2 - c.v l) (c.Del / 2 - c.v l) N a)
        (C.gridL (5 / 2 - c.v l) (c.Del / 2 - c.v l) N a + ((c.Del / 2 - c.v l) - (5 / 2 - c.v l)) / (6 * N) - 1) n)
  else ∅
def RichAt (c : Cfg) (l N R : ℕ) (grid : ℕ → Finset ℝ) (grid1 : Finset ℝ) : Prop :=
  N ≤ grid1.card ∧ ∀ a, 1 ≤ a → a ≤ N → ∀ n ≤ R, ∃ y : Fin (n + 1) → ℝ, Function.Injective y ∧
    (∀ j, y j ∈ grid a) ∧
    ∑ j, |Formalism.FourierDecayAlt.F7.lagCo y j| ≤ (28 * N / ((c.Del / 2 - c.v l) - (5 / 2 - c.v l))) ^ n
end GridsCh
section GridsChS
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
end GridsChS
end Formalism.L2.SG.Pf.CarrierSz


