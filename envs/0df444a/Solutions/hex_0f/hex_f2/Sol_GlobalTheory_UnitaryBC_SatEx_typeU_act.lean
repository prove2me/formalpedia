-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.SatEx.typeU_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:48:19.313607+00:00
-- url     : https://prove2.me/submissions/4db8517d-6d2d-48fd-a5f7-55b23d9157ac

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParameterSphericalUnramifiedUnitary
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterDefiniteUnitaryInertPlace
import Theorems.hex_54.hex_12.Thm_GlobalTheory_UnitaryBC_SatEx_cLoc_infU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.CuspRep.LocEx Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.SatEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {π : Submodule ℂ (UA E n → ℂ)} {w : HeightOneSpectrum (𝓞 E)} {H : Type} [Group H]
namespace GlobalTheory.UnitaryBC.SatEx
theorem _root_.solution {hst : ∀ x, ∀ φ ∈ π, rightReg ℂ (UA E n) ℂ x φ ∈ π} {L : Subgroup (finU E n)}
    {C : Submodule ℂ (infU E n → ℂ)} {j : H →* UA E n} (hZ : ∀ x, cLoc w x = 1 → ∀ h, x * j h = j h * x) (h : H)
    (v : π) (hv : v ∈ typeU π w L C) : pull π hst j h v ∈ typeU π w L C := by
  refine ⟨fun k h1 h2 => ?_, fun g => ?_⟩
  · change RU E n k (RU E n (j h) v.1) = RU E n (j h) v.1
    rw [← Module.End.mul_apply, ← map_mul, hZ _ h2, map_mul, Module.End.mul_apply, hv.1 k h1 h2]
  · have e : (fun y : infU E n => (pull π hst j h v).1 (g * (y : UA E n))) =
        fun y : infU E n => v.1 (g * j h * (y : UA E n)) := funext fun y => by
      change v.1 (g * y * j h) = _
      rw [mul_assoc, mul_assoc, hZ _ (cLoc_infU w y)]
    rw [e]
    exact hv.2 _
end GlobalTheory.UnitaryBC.SatEx
