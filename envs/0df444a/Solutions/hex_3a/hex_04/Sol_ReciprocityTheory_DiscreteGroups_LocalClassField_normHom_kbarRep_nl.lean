-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.normHom_kbarRep_nl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:16:52.710489+00:00
-- url     : https://prove2.me/submissions/e8884f1f-9e3f-41a3-8f6c-1bd9799e29f3

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
import Theorems.hex_0e.hex_7f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_congr
import Theorems.hex_fa.hex_c9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finite_GalLK
import Theorems.hex_2c.hex_3f.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_kbarRep_mul
import Theorems.hex_1f.hex_ed.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_kbarRep_out
import Theorems.hex_1a.hex_8c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_normHom_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
open scoped commutatorElement
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hL : FiniteDimensional ℚ_[p] L) [(subG p K L).Normal] (σ : GK p K) (y : KbarMult p)
    (hy : y ∈ multOf p L) : normHom p K L (kbarRep p K σ y) = normHom p K L y := by
  have : Finite (GK p K ⧸ subG p K L) := finite_GalLK hL
  have := Fintype.ofFinite (GK p K ⧸ subG p K L)
  rw [normHom_apply, normHom_apply]
  calc ∑ c : GK p K ⧸ subG p K L, kbarRep p K c.out (kbarRep p K σ y)
      = ∑ c : GalLK p K L, kbarRep p K ((Equiv.mulRight (QuotientGroup.mk σ : GalLK p K L)) c).out y := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← kbarRep_mul, ← kbarRep_out y hy (c.out * σ)]
        congr 3
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
        rfl
    _ = _ := Equiv.sum_comp _ (fun c : GalLK p K L => kbarRep p K c.out y)
end ReciprocityTheory.DiscreteGroups.LocalClassField
