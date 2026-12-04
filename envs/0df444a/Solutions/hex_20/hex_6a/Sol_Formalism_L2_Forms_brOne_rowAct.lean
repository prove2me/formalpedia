-- Prove2me | solution 1 for Formalism.L2.Forms.brOne_rowAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:29:34.003077+00:00
-- url     : https://prove2.me/submissions/a7425f31-acb5-4dad-9372-d671b81412ac

import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
import Theorems.hex_72.hex_b6.Thm_Formalism_L2_Forms_detPow_embGL
import Theorems.hex_0d.hex_b9.Thm_Formalism_L2_Forms_rowAct_tr_eq
import Theorems.hex_10.hex_a4.Thm_Formalism_BasicNotions_rowAct_tr_eq
import Theorems.hex_c3.hex_6c.Thm_Formalism_L2_Ker_brOne_sqAct
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix MvPolynomial
namespace Formalism.L2.Forms
theorem _root_.solution {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
    (hS : Formalism.L2.Col.Br.SameShift l s) (G : GL (Fin n) ℂ) (f : MvPolynomial (Fin N × Fin N) ℂ) :
    Formalism.L2.Ker.brOne ℂ hN l s (Formalism.GradedWeylDivisibility.rowAct ℂ (n := N)
              ((Formalism.MainNotions.PrimeDegreeVariant.embGL ℂ n N hN.symm G : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).transpose f) =
      Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (G : Matrix (Fin n) (Fin n) ℂ).transpose (Formalism.L2.Ker.brOne ℂ hN l s f) := by
  rw [rowAct_tr_eq l, rowAct_tr_eq s, map_smul, Formalism.L2.Ker.brOne_sqAct hN l s hS G f, detPow_embGL]
  rw [show s.detShift = l.detShift from hS]
end Formalism.L2.Forms
