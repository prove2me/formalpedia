-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.prod_range_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:11:28.177386+00:00
-- url     : https://prove2.me/submissions/eb2a61ff-0b46-438b-bd67-7872c057a25b

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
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
theorem _root_.solution {M : Type*} [CommMonoid M] (f : ℕ → M) {A L : ℕ} (hL : L ≤ A)
    (h1 : ∀ α, L ≤ α → α < A → f α = 1) : ∏ α ∈ Finset.range A, f α = ∏ α ∈ Finset.range L, f α := by
  refine (Finset.prod_subset (Finset.range_subset.mpr fun x hx => Finset.mem_range.mpr (by omega)) fun α hA hL' => ?_).symm
  rw [Finset.mem_range] at hA hL'
  exact h1 α (by omega) hA
end Formalism.IndefR.Fock.IoExist
