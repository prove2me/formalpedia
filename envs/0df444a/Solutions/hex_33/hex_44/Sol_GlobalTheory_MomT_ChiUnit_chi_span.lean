-- Prove2me | solution 1 for GlobalTheory.MomT.ChiUnit.chi_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:19:23.762754+00:00
-- url     : https://prove2.me/submissions/cf79bae2-527e-4887-aa81-300f972928ee

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal
import Definitions.hex_67.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVDetLat
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_cd.hex_6a.Thm_GlobalTheory_IdealTransport_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ChiUnit
open GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
variable {D : D7} {X : Fields} {s : Seam D X} {χ : TaylorLogMetric.IdE D → ℂ}
namespace GlobalTheory.MomT.ChiUnit
theorem _root_.solution (hs : s.Ok) (hχ : TaylorLogMetric.IsChi D χ) {y : X.E} (hy : star y * y = 1) :
    χ (idTo s (Submodule.span (𝓞 X.E) {y})) = ∏ τ, (s.σ₀ (X.emb τ y))⁻¹ := by
  obtain ⟨-, -, -, t4, -⟩ := GlobalTheory.IdealTransport.transport D X s
  letI := D.host.cmStar
  have hst : star (s.iE y) = s.iE (star y) := by
    apply D.host.φ₀.injective
    rw [hs.2]
    change D.host.φ₀ (@NumberField.IsCMField.complexConj D.host.E _ _
      (D.host.isCMField_hostE) _ (s.iE y)) = _
    rw [NumberField.IsCMField.complexEmbedding_complexConj, Formalism.HC.HostAx.conjE_apply]
  have hu : s.iE y ∈ unitary D.host.E := by
    rw [Unitary.mem_iff, mul_comm (s.iE y), and_self, hst, ← map_mul, hy, map_one]
  have := hχ.2 ⟨_, hu⟩
  rw [t4, this, ← s.iT.prod_comp]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [hs.1]
end GlobalTheory.MomT.ChiUnit
