-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vUnit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:06:40.917932+00:00
-- url     : https://prove2.me/submissions/de5cb18f-e05c-4f44-b6b1-4b1b1d32f9e3

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_4f.hex_4e.Thm_Formalism_MainNotions_G_LatticeSystems_ln_length_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (G : GAtP p) (hp0 : (p : G.O) ≠ 0) :
    vUnit G = ((Module.length G.O (G.O ⧸ Ideal.span {(p : G.O)})).toNat : ℝ) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible G.O
  obtain ⟨e, u, hau⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have hlen : Module.length G.O (G.O ⧸ Ideal.span {(p : G.O)}) = e := by
    rw [hau, Ideal.span_singleton_mul_left_unit u.isUnit]
    exact ln_length_pow ϖ hϖ e
  have hv : IsDiscreteValuationRing.addVal G.O (p : G.O) = e :=
    IsDiscreteValuationRing.addVal_def _ u hϖ e hau
  unfold vUnit
  rw [hlen, hv]
end Formalism.MainNotions.FormalGroupSystem.Pf
