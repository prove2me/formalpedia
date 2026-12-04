-- Prove2me | solution 1 for P2M_Formalism_IndefR_Fock_IoExist_prod_telescope__2c553ea871da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:29.351083+00:00
-- url     : https://prove2.me/submissions/2ec08c77-2fa0-447c-95f8-203ffa3847aa

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_f4.hex_0c.Thm_Formalism_IndefR_Fock_IoExist_prod_telescope
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution {M : Type*} [CommMonoid M] (g : ℕ → M) (f : ℕ → ℕ) (hf : Antitone f) (P : ℕ)
    (h0 : ∀ i, P ≤ i → f i = 0) :
    ∏ i ∈ Finset.range P, (∏ α ∈ Finset.range (i + 1), g α) ^ (f i - if i + 1 < P then f (i + 1) else 0) =
      ∏ α ∈ Finset.range P, g α ^ f α := by
  rw [← prod_telescope g f hf P, h0 P le_rfl, pow_zero, mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  split_ifs with h
  · rfl
  · rw [h0 (i + 1) (by omega)]
end Formalism.IndefR.Fock.IoExist
