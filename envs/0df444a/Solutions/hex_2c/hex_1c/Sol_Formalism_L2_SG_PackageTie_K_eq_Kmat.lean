-- Prove2me | solution 1 for Formalism.L2.SG.PackageTie.K_eq_Kmat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:45:42.877218+00:00
-- url     : https://prove2.me/submissions/db223d17-8c50-453c-9de0-ccfb7e8479b2

import Mathlib
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
import Theorems.hex_0c.hex_e7.Thm_Formalism_L2_SG_PackageTie_continuous_J
import Theorems.hex_90.hex_6c.Thm_Formalism_L2_SG_PackageTie_op_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PackageTie
open Formalism.MainNotions.S Formalism.MainNotions.S.Draft Formalism.BasicNotions
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {Word Tau : Type} [Fintype Tau] {hc : Word → Tau → HCParam R}
  {s : SData R F E sig Word Tau hc} {u u' : Word}
  {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {X : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁} {e : τ ≃ s.Term u u'} {J : (s.Cu u' →L[ℂ] s.Cu u) →ₗ[ℂ] H}
namespace Formalism.L2.SG.PackageTie
theorem _root_.solution (hT : TieAt s u u' X e J) (hexp : KExpansion s u u') : X.K = J (Kmat s u u') := by
  have h : HasSum (fun t => J (s.aTerm u u' (e t))) (J (Kmat s u u')) :=
    (e.hasSum_iff (f := fun x => J (s.aTerm u u' x))).mpr (hexp.map J (continuous_J J))
  show ∑' t, X.op t = _
  rw [op_eq hT]
  exact h.tsum_eq
end Formalism.L2.SG.PackageTie
