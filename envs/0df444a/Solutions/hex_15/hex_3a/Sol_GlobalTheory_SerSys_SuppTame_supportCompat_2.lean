-- Prove2me | solution 2 for GlobalTheory.SerSys.SuppTame.supportCompat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:54:10.850852+00:00
-- url     : https://prove2.me/submissions/c2fc8c91-259f-49de-b3f1-08bd7521073d

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalOfIsSubquotient
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationUnitsMapEqOne
import Definitions.hex_f9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtTensorTwistApply
import Definitions.hex_ce.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientComp
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffTendsto
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSupportCompatible
import Theorems.hex_eb.hex_30.Thm_GlobalTheory_SerSys_SuppTame_chain
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b8.hex_1f.Thm_GlobalTheory_CuspCoef_isSupercuspidal_of_isCuspidal
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_12.hex_5b.Thm_GlobalTheory_SuppIne_suppIne
import Theorems.hex_35.hex_e6.Thm_GlobalTheory_TypeRec_TwistInert_inePol_inert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.SuppTame
namespace GlobalTheory.SerSys.SuppTame
theorem _root_.solution : GlobalTheory.Published.ZelevinskyPolynomialRing → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut) (I : Ident D) (rc : GlobalTheory.SerSys.Corr D), IsRc hL T I rc → ∀ k v, TameGen.SupportCompat (fun a => D.naut.inePol a (D.ntypes.tg k v)) (fun π : Supp.GLRep _ => rc k v π.1 π.2) := by
  intro hZ hL D T I rc hrc k v π hi hs
  obtain ⟨L, y, hind, hsc, hsup, hf⟩ := chain hZ (D.host.g k) π hi hs
  refine ⟨L, hind, fun ρ hρ => ?_, ?_⟩
  · obtain ⟨h0, h1, -, -, h3⟩ := hsc ρ hρ
    exact ⟨h0, h1, GlobalTheory.CuspCoef.isSupercuspidal_of_isCuspidal ℚ_[D.host.g k] ρ.1 _ ρ.2.ρ h3⟩
  show D.naut.inePol (rc k v π.1 π.2) (D.ntypes.tg k v) =
    (L.map fun ρ => D.naut.inePol (rc k v ρ.1 ρ.2) (D.ntypes.tg k v)).prod
  rw [GlobalTheory.SuppIne.suppIne hL D T I rc hrc k v π y hsup]
  congr 1
  clear hsup hind hsc
  induction hf with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨hs', hi', hin⟩ := h
    rw [List.map_cons, List.map_cons, ih, GlobalTheory.TypeRec.TwistInert.inePol_inert hL D T I rc hrc k v _ hs' hi' _ hin]
end GlobalTheory.SerSys.SuppTame
