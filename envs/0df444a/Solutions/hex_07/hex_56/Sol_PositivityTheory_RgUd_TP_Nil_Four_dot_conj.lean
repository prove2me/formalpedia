-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Four.dot_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:41:06.569904+00:00
-- url     : https://prove2.me/submissions/f2f6c656-0cde-4ba4-864e-50b10c2ccfef

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_a0.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceEqZeroOfQZ
import Definitions.hex_ed.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceNilpotentConeProjection
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoxInvariantSnd
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddCharConductorIntegersContinuousNeOneStatement
import Definitions.hex_ab.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_DistribHaarCharAdU
import Theorems.hex_a9.hex_ff.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_conj_mul
import Theorems.hex_84.hex_f4.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_E_mem
import Theorems.hex_ee.hex_c0.Thm_GlobalTheory_AdelicU_conj_mul
import Theorems.hex_84.hex_90.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_E_mem
import Theorems.hex_c7.hex_22.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_dot_D


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
variable {τ Z}
variable (τ Z)
variable {τ Z}
namespace PositivityTheory.RgUd.TP.Nil.Four
theorem _root_.solution (h : Hyp τ Z) {g : GL (Fin n) k} (hg : g ∈ Gz Z) (u : Fin (dd Z) → k)
    {x : Matrix (Fin n) (Fin n) k} (hx : x ∈ Bz Z) :
    adL hg u ⬝ᵥ D τ Z (g.val * x * g⁻¹.val) = u ⬝ᵥ D τ Z x := by
  rw [dot_D, dot_D, E_adL, conj_mul, tau_conj h hg (mul_mem_Bz Z (E_mem Z u) hx)]
end PositivityTheory.RgUd.TP.Nil.Four
