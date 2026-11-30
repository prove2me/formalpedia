-- Prove2me | Definitions.hex_04.hex_17.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFamilyConstant
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_StatementFamilyConstant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T09:00:58.282766+00:00
-- url     : https://prove2.me/theorems/04178181-f254-4820-afd8-a3cd234224de
-- title:
--   Statement Family Constant
-- statement:
--   Definitions and structural lemmas for Statement Family Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StatementFamilyConstant.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TwistedThetaFamilies
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
def TwistedThetaFamily (D : D7) (C : ℝ) : Prop := GL3Theta.TwistedThetaTheorem D C fun cc δ e => StandardLatticesGL3.natTie D cc δ e
def Stmt (D : D7) (C : ℝ) : Prop := GL3Theta.Adm3s D → StandardLatticesGL3.AdmDext D → GL3Theta.aux₃ D ∧ TwistedThetaFamily D C
def AdmF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop := GL3Theta.AdmF Fm ∧ StandardLatticesGL3.AdmExtF Fm
def TwistedThetaOnFamily {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C : ℝ) : Prop := GL3Theta.Fam (fun D => TwistedThetaFamily D C) Fm
def StatementFamilyConstant {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C : ℝ) : Prop := AdmF Fm → GL3Theta.ConclusionOnFamily Fm ∧ TwistedThetaOnFamily Fm C
def KudlaFamilyStatement {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop := AdmF Fm → GL3Theta.ConclusionOnFamily Fm ∧ ∃ C : ℝ, TwistedThetaOnFamily Fm C
end Formalism.MainNotions.TwistedThetaFamilies


