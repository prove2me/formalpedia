-- Prove2me | solution 1 for Formalism.IndefR.Fock.Skew.heis_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:06:09.424863+00:00
-- url     : https://prove2.me/submissions/a66aa7dd-7cb6-422e-bd70-fa07d187fb5b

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
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D} (f g : WO S T → ℂ)
    (v w : WO S T) :
    heisO ψ S T v f w * starRingEnd ℂ (heisO ψ S T v g w) = f (w + v) * starRingEnd ℂ (g (w + v)) := by
  unfold heisO
  rw [map_mul]
  calc _ = (ψ (symplOH S T w v) * starRingEnd ℂ (ψ (symplOH S T w v))) * (f (w + v) * starRingEnd ℂ (g (w + v))) := by
        ring
    _ = _ := by rw [psi_mul_conj hψ]; ring
end Formalism.IndefR.Fock.Skew
