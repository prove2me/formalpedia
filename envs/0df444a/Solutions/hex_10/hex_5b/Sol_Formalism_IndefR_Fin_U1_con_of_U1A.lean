-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.con_of_U1A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:20:45.120399+00:00
-- url     : https://prove2.me/submissions/29a678cc-647e-4381-96ff-524e7750a40b

import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
import Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
import Theorems.hex_b9.hex_c0.Thm_Formalism_IndefR_Fin_U1_pt_co
import Theorems.hex_58.hex_87.Thm_Formalism_IndefR_Fin_U1_pt_inj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7}
variable (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)
include hδ hδ0 hΔ
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (x : FirstPropositionFrame D) :
    coA δ hδ hδ0 ((x : (AE D)ˣ) : AE D) * coA δ hδ hδ0 ((x : (AE D)ˣ) : AE D) -
      DA Δ * (coB δ hδ hδ0 ((x : (AE D)ˣ) : AE D) * coB δ hδ hδ0 ((x : (AE D)ˣ) : AE D)) = 1 := by
  have hx : ((x : (AE D)ˣ) : AE D) * cA D ((x : (AE D)ˣ) : AE D) = 1 := x.2
  have e := pt_co δ hδ hδ0 ((x : (AE D)ˣ) : AE D)
  set a := coA δ hδ hδ0 ((x : (AE D)ˣ) : AE D)
  set b := coB δ hδ hδ0 ((x : (AE D)ˣ) : AE D)
  rw [← e, cA_pt δ hδ, pt_norm δ Δ hΔ, ← pt_one δ] at hx
  exact (pt_inj δ hδ hδ0 hx).1
end Formalism.IndefR.Fin.U1
