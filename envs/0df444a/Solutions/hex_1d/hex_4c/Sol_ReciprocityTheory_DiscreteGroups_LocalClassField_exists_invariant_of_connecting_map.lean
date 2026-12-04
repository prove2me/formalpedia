-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_invariant_of_connecting_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:12:06.277803+00:00
-- url     : https://prove2.me/submissions/71571a95-4363-44a8-97ea-0608f29c9808

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_c7.hex_ab.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_HSubsingletonOfUniquelyDivisible
import Definitions.hex_7e.hex_72.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsCT
import Definitions.hex_cd.hex_a9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrUnrA
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Theorems.hex_58.hex_df.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_valuation_unramified_closure_h2_bijective
import Theorems.hex_07.hex_2b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayer_Kur_cls
import Theorems.hex_6a.hex_12.Thm_ReciprocityTheory_Coh_admissibility_holds
import Theorems.hex_61.hex_13.Thm_ReciprocityTheory_Coh_lES_holds
import Theorems.hex_b7.hex_49.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_admissible_int_rat_sequence
import Theorems.hex_c0.hex_ee.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_conn_cls_of_lift
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_h2_int_equiv_rat_mod_int
import Theorems.hex_bc.hex_59.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isZHat_GalKur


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
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) :
    ∃ f : (urT p K).H 2 ≃+ QZ, IsInv p K f.toAddMonoidHom ∧
      ∀ δ, Cx.IsConn (trivMap (GalLK p K (MaximalUnramifiedExtension p K)) (Int.castAddHom ℚ)).hom
        (trivMap (GalLK p K (MaximalUnramifiedExtension p K)) (QuotientAddGroup.mk' (Int.castAddHom ℚ).range)).hom δ →
      ∀ (c : (urT p K).H 2) (x) (hx),
        (vLayer p K (MaximalUnramifiedExtension p K)).hom.H 2 c = δ 1 ((trivRep (GalLK p K (MaximalUnramifiedExtension p K)) QZ).coch.cls 1 x hx) →
        f c = x.1 ![frobLK p K (MaximalUnramifiedExtension p K)] := by
  obtain ⟨e, he⟩ := exists_h2_int_equiv_rat_mod_int (GalLK p K (MaximalUnramifiedExtension p K)) (frobLK p K (MaximalUnramifiedExtension p K)) (isZHat_GalKur hK)
  refine ⟨(AddEquiv.ofBijective ((vLayer p K (MaximalUnramifiedExtension p K)).hom.H 2).toAddMonoidHom
    (valuation_unramified_closure_h2_bijective hK)).trans e, ?_, ?_⟩
  · intro π t m z hz _ hπ ht hm hzm
    have s := admissibility_holds ℤ _ _ _ _ _ _ (admissible_int_rat_sequence (GalLK p K (MaximalUnramifiedExtension p K)))
    obtain ⟨⟨δ, h1, -⟩, -⟩ := lES_holds ℤ _ _ _ _ _ s
    obtain ⟨x, hx, y, hy, e1, e2, e3⟩ := conn_cls_of_lift δ h1 t ht m hm
    show e ((vLayer p K (MaximalUnramifiedExtension p K)).hom.H 2 ((urT p K).coch.cls 2 z hz)) = _
    rw [vLayer_Kur_cls hK π hπ m z hz hzm y hy e2]
    exact (congrArg e e3.symm).trans ((he δ h1 x hx).trans (e1 _))
  · intro δ hδ c x hx h
    show e ((vLayer p K (MaximalUnramifiedExtension p K)).hom.H 2 c) = _
    exact (congrArg e h).trans (he δ hδ x hx)
end ReciprocityTheory.DiscreteGroups.LocalClassField
