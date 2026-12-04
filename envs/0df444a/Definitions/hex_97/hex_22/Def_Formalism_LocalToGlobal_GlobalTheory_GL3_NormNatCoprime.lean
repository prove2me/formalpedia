-- Prove2me | Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:46:57.018811+00:00
-- url     : https://prove2.me/theorems/9722d373-37f1-5545-a52c-3c20886d193a
-- title:
--   Norm Nat Coprime
-- statement:
--   Definitions and structural lemmas for Norm Nat Coprime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/NormNatCoprime.lean

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7}
theorem emb_mem (τ : D.what₂.Tau) (x : D.host.E) : embT D τ x ∈ Qbar := by
  unfold Qbar embT
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hy : IsAlgebraic ℚ ((D.host.emb ↑(D.eTau τ)) x) :=
    (hx.map (D.host.emb ↑(D.eTau τ)).toRatAlgHom).isAlgebraic
  first
    | exact mem_algebraicClosure_iff.mpr hy
    | exact IntermediateField.mem_algebraicClosure_iff.mpr hy
    | exact (mem_algebraicClosure_iff' ).mpr hy.isIntegral
def embQ (τ : D.what₂.Tau) : D.host.E →+* Qbar := (embT D τ).codRestrict Qbar (emb_mem τ)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC


