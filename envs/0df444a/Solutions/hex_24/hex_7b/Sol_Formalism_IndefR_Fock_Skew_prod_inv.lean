-- Prove2me | solution 1 for Formalism.IndefR.Fock.Skew.prod_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:25:12.34102+00:00
-- url     : https://prove2.me/submissions/66c56719-9fe5-4753-a9e2-b863b889c917

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
import Theorems.hex_eb.hex_75.Thm_Formalism_IndefR_Fock_Skew_psi_mul_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Skew
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fock.Skew
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D} {f g : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) (hg : IsThetaFunO ψ S T g) (γ : ratL T S) (w : WO S T) :
    f (γ +ᵥ w) * starRingEnd ℂ (g (γ +ᵥ w)) = f w * starRingEnd ℂ (g w) := by
  obtain ⟨e, he⟩ := γ.2
  have hγ : γ +ᵥ w = ratW T S e + w := by
    show (γ : WO S T) + w = _
    rw [← he]
    rfl
  rw [hγ, hf.quasi, hg.quasi, map_mul]
  calc _ = (ψ (-(symplOH S T (ratW T S e) w)) * starRingEnd ℂ (ψ (-(symplOH S T (ratW T S e) w)))) *
        (f w * starRingEnd ℂ (g w)) := by ring
    _ = _ := by rw [psi_mul_conj hψ]; ring
end Formalism.IndefR.Fock.Skew
