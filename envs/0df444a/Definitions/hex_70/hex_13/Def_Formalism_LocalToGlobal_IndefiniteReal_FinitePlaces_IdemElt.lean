-- Prove2me | Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:43:23.239745+00:00
-- url     : https://prove2.me/theorems/7013e4bb-cb52-52dd-b47e-1c424caae48d
-- title:
--   Idem Elt
-- statement:
--   Definitions and structural lemmas for Idem Elt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Glob
variable {D : D7}
theorem isIntegral_star (x : 𝓞 D.host.E) : IsIntegral ℤ (star (x : D.host.E)) := (NumberField.RingOfIntegers.isIntegral_coe x).map (starRingEnd D.host.E).toIntAlgHom
def starO (x : 𝓞 D.host.E) : 𝓞 D.host.E := ⟨star (x : D.host.E), isIntegral_star x⟩
instance finiteFE : Module.Finite D.host.F D.host.E :=
  Module.finite_of_finrank_pos (by rw [D.sp.cm.deg2]; norm_num)
end Glob
section Elt
variable {D : D7} (v : HeightOneSpectrum (𝓞 D.host.F))
def phiE (a : v.adicCompletion D.host.F) : AE D := algebraMap (AF D.host.F) (AE D) (sA v a)
def compV (ι : D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F) :
    Af D.host.F ⊗[D.host.F] D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F :=
  Algebra.TensorProduct.lift (evalV D.host.F v) ι (fun _ _ => Commute.all _ _)
end Elt
end Formalism.IndefR.Fin
end


