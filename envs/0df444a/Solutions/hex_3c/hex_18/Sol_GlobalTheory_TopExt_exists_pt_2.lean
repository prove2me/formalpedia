-- Prove2me | solution 2 for GlobalTheory.TopExt.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:54.627709+00:00
-- url     : https://prove2.me/submissions/6713c46b-c4e2-4d33-aadf-5e660734c855

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
import Theorems.hex_cf.hex_ae.Thm_GlobalTheory_TopExt_gram_unit
import Theorems.hex_21.hex_0b.Thm_GlobalTheory_TopExt_prj_emb
import Theorems.hex_2a.hex_29.Thm_GlobalTheory_TopExt_exists_ext
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_AutFunCounterexample_gram_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
namespace GlobalTheory.TopExt
theorem _root_.solution (d : HermitianOrthogonalExtensionData A B 1 1) (h : GA D A) :
    ∃ g : GA D B, (matHom B g).1 = extM ((emb d).map (incA D)) ((prj d).map (incA D)) (matHom A h).1 := by
  have q2 : cT σ (emb d) * B.gram = A.gram * prj d := by
    rw [prj, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (gram_unit A), Matrix.one_mul]
  have q1 : B.gram * emb d = cT σ (prj d) * A.gram := by
    have := congrArg (cT σ) q2
    rwa [cT_mul, cT_mul, gram_herm, cT_cT, gram_herm] at this
  exact exists_ext (R := AF D.host.F) D.sp.cm.sig B.gram A.gram (emb d) (prj d) q1 q2 (prj_emb d) h
end GlobalTheory.TopExt
