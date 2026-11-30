-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcLinear_proof_3a734aff306f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:43:22.368626+00:00
-- url     : https://prove2.me/submissions/6b305384-1f35-4697-b153-6f5ab291f4d5

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_e2.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinear
import Theorems.hex_75.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_span_alpha_094b3f642f84
import Theorems.hex_14.hex_72.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearForms_linFormsIndep_e545ecf1b831

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open StackedExceptionalLinearForms
namespace GroundTheory.Heights₂.Heights
namespace DualStackedExcLinear
theorem _root_.solution (hEx : DualStackedExcResidueExists.Statement)
    (hBase : DualStackedExcBaseLe.Statement) (hLe : DualStackedExcLinPrimeLe.Statement) :
    DualStackedExcLinear.Statement := by
  intro K _ _ i F F' T _ _ b b' a hi hlt hcov hab E hE
  obtain ⟨k, hk, hkf, α, M, hD, hcard⟩ := hEx K i F F' T b b' a hi hlt hcov hab
  have h1 : stackedBase b' a ≤ linPrime α M := hBase K i F F' T b b' a hi hlt hcov hab k α M hD
  have h2 : linPrime α M ≤ E := hLe K i F F' T b b' a hi hlt hcov hab k α M hD E hE.1.1.1 hE.1.1.2 hE.2
  have hprime : (linPrime α M).IsPrime := RingHom.ker_isPrime _
  exact ⟨k, hk, hkf, α, M, span_alpha hD, linFormsIndep hD, le_antisymm (hE.1.2 ⟨hprime, h1⟩ h2) h2, hcard⟩
end DualStackedExcLinear
end GroundTheory.Heights₂.Heights
