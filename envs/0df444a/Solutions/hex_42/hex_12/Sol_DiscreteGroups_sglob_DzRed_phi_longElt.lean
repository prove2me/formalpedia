-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.phi_longElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:04:53.542493+00:00
-- url     : https://prove2.me/submissions/722714a1-52d4-4f31-9bde-2d4cb355f7c3

import Mathlib
import Definitions.hex_92.hex_6a.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsFunctionalNe
import Definitions.hex_44.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedF
import Theorems.hex_e5.hex_56.Thm_DiscreteGroups_sglob_DzRed_map_longElt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
  GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution (n : ℕ) :
    Matrix.GeneralLinearGroup.map i.toRingHom (inc g n (longElt n ℤ_[g])) = longElt n (w.adicCompletion E) := by
  show Matrix.GeneralLinearGroup.map i.toRingHom
    (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[g] ℚ_[g]) (longElt n ℤ_[g])) = _
  rw [map_longElt, map_longElt]
end DiscreteGroups.sglob.DzRed
