-- Prove2me | solution 1 for UpperTheory.V.U3.Mop.origin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:52.699129+00:00
-- url     : https://prove2.me/submissions/2b890a52-eb66-4050-9f3d-01320d8f67cd

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Theorems.hex_a5.hex_74.Thm_GlobalTheory_algHom_sub_constantCoeff_mem
import Theorems.hex_d0.hex_69.Thm_P2M_UpperTheory_V_Alg_WPres_origin___2faba994ee10


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.U3 UpperTheory.V.U3.Mop
namespace UpperTheory.V.U3.Mop
theorem _root_.solution {O X R : Type} [CommRing O] [AddCommGroup X] [CommRing R] [Algebra O R] (W : WPres O X R)
    (y : R →ₐ[O] O) (hy : ∀ s, y (W.z s) = 0) : ∃ h : W.HasOrigin, W.origin h = y := by
  have key : ∀ F, y (W.π F) = MvPowerSeries.constantCoeff F := fun F => by
    have := GlobalTheory.algHom_sub_constantCoeff_mem (K := ⊥) (y.comp W.π) (fun s => hy s) F
    rw [Ideal.mem_bot, sub_eq_zero] at this
    exact this
  refine ⟨fun F hF => by rw [← key, hF, map_zero], AlgHom.ext fun x => ?_⟩
  obtain ⟨F, rfl⟩ := W.surj x
  exact (W.origin_π _ F).trans (key F).symm
end UpperTheory.V.U3.Mop
