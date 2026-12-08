-- Prove2me | solution 1 for Formalism.L2.Col.LevExtC_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:43:57.592019+00:00
-- url     : https://prove2.me/submissions/d6f64d10-b776-42f5-a03d-8d05a9d5ad25

import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ₀ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  {SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (hSG : Pr.vGs ⊆ SG') (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
namespace Formalism.L2.Col
theorem _root_.solution : LevExtC (LevCh.one Λ₀) () hSG ΛM ↔ LevExt Λ₀ hSG ΛM := Iff.rfl
end Formalism.L2.Col
