-- Prove2me | solution 1 for Formalism.IndefR.Fin.lsd_AA_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:55:55.097603+00:00
-- url     : https://prove2.me/submissions/531eec84-acf8-402d-a947-cffad2dc920d

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_13.hex_a0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExApp
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5a.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LatticeVariant
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
namespace Formalism.IndefR.Fin
theorem _root_.solution : ∃ c : D.host.E, c ∈ D.host.AA ∧ c ≠ 0 := by
  by_contra h
  push_neg at h
  have h0 : D.host.AA = 0 := by
    ext x
    rw [FractionalIdeal.mem_zero_iff]
    exact ⟨fun hx => h x hx, fun hx => by
      subst hx; exact Submodule.zero_mem (D.host.AA : Submodule (𝓞 D.host.E) D.host.E)⟩
  have := Formalism.IndefR.Fin.factPrincipalDatum D.R D.host
  rw [h0, mul_zero, zero_mul, zero_mul] at this
  exact zero_ne_one this
end Formalism.IndefR.Fin
