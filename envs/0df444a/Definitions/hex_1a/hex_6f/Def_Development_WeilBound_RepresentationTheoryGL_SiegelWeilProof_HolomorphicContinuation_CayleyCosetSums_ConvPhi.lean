-- Prove2me | Definitions.hex_1a.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ConvPhi
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ConvPhi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T03:41:07.926079+00:00
-- url     : https://prove2.me/theorems/1a6f5b6b-bb04-5a9b-a103-634effe57fad
-- title:
--   Conv Phi
-- statement:
--   Definitions and structural lemmas for Conv Phi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ConvPhi.lean

import Mathlib
import Definitions.hex_58.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_GRHaar
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_10.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FactorL
import Definitions.hex_9c.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousSecondCayleyBlockMapBis
import Theorems.hex_9d.hex_e0.Thm_PositivityTheory_Rg_Sw_AbsSt_kRCpt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
namespace PositivityTheory.Rg.Sw.HSt.Conv
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt.GRH
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
instance krCpt (n : ℕ) : CompactSpace (KR n) := kRCpt n
def phi (m : ℕ) (e : ℤ) (w : ℂ) (u : GR n) : ℂ := F0 m 0 e u * ((hLoc u : ℝ) : ℂ) ^ w
def tw (m : ℕ) (e : ℤ) (μK : Measure (KR n)) (β : M2 n → ℝ) (X : M2 n) : ℂ :=
  ∫ k : KR n, (F0 m 0 e (k : GR n))⁻¹ * (β ((mR (k : GR n))ᴴ * X) : ℂ) ∂μK
def cw (m : ℕ) (e : ℤ) (ν : Measure (GR n)) (μK : Measure (KR n)) (β : M2 n → ℝ) (w : ℂ) : ℂ :=
  ∫ u : GR n, phi m e w u * tw m e μK β (mR u) ∂ν
end PositivityTheory.Rg.Sw.HSt.Conv


