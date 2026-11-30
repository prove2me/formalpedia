-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.AStep.valLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:33.9884+00:00
-- url     : https://prove2.me/submissions/8d3ea730-ddd3-4e02-a32e-d91cbe9150ad

import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_85.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_IsExtAtOfDiff
import Theorems.hex_29.hex_6e.Thm_PositivityTheory_SiegelWeilFormula_AStep_isExtAt_entire
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_Cont_CoeffAt_unique
import Theorems.hex_d9.hex_30.Thm_GlobalTheory_Cont_HolValueAt_unique
import Theorems.hex_16.hex_d7.Thm_GlobalTheory_Cont_ValueAt_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology GlobalTheory.Cont
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.AStep
namespace PositivityTheory.SiegelWeilFormula.AStep
theorem _root_.solution (h h' : ℂ → ℂ) (t : ℝ) (α β s₀ v v' : ℂ) (hl : ∀ z : ℂ, t < z.re → h' z = Complex.exp (α + β * z) * h z)
    (hv : HolValueAt h s₀ v) (hv' : HolValueAt h' s₀ v') : v' = Complex.exp (α + β * s₀) * v := by
  have hx : Differentiable ℂ fun z => Complex.exp (α + β * z) := by fun_prop
  have h1 : HolValueAt (fun z => Complex.exp (α + β * z)) s₀ (Complex.exp (α + β * s₀)) :=
    ⟨_, isExtAt_entire hx s₀, hx.analyticAt s₀, rfl⟩
  have h2 := (h1.mul hv).congr ⟨t, fun z hz => (hl z hz).symm⟩
  exact hv'.unique h2
end PositivityTheory.SiegelWeilFormula.AStep
