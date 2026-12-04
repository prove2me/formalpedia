-- Prove2me | solution 1 for Formalism.IndefR.Fock.Skew.dRhoSkew_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:06:36.017289+00:00
-- url     : https://prove2.me/submissions/c5397541-2d74-4a41-a9be-db241d14a666

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
import Theorems.hex_0d.hex_fe.Thm_Formalism_IndefR_Fock_Skew_skew_core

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
theorem _root_.solution (D : D7) (hT : Formalism.IndefR.Fock.Sk.ThetaDRho D) : Formalism.IndefR.Fock.Sk.DRhoSkew D := by
  intro ψ θ hstd hinf hline S T τ z μ 𝓕 hcov f g hf hg
  obtain ⟨hdf, hderf⟩ := hT ψ θ hstd hinf hline S T τ z f hf
  obtain ⟨hdg, hderg⟩ := hT ψ θ hstd hinf hline S T τ z g hg
  obtain ⟨hHaar, h𝓕, h1⟩ := hcov
  exact skew_core hstd μ 𝓕 h𝓕 h1 (lineAt θ τ z) f g _ _ hf hg hdf hdg hderf hderg
end Formalism.IndefR.Fock.Skew
