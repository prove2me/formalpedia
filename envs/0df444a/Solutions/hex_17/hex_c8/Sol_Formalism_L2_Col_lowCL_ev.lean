-- Prove2me | solution 1 for Formalism.L2.Col.lowCL_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:44:31.154864+00:00
-- url     : https://prove2.me/submissions/3d6a8619-e64f-46e3-8440-d3c3e2693d99

import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  (Λm : LevFam X.E X.K (R.N R.m) Pr.vGs)
  {SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (hSG : Pr.vGs ⊆ SG')
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
variable {W ΛM}
variable {Λm}
namespace Formalism.L2.Col
theorem _root_.solution (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (u : Pr.Word)
    (x : VV X.K (W.lamTrue u R.m)) :
    lowCL W Λm ΛM σ₀ hσ u ((topEv W Λm σ₀ hσ u).ev x) = (ptEv W ΛM σ₀ hσ).ev (brC W u x) :=
  (topEv W Λm σ₀ hσ u).extend_ev _ x
end Formalism.L2.Col
