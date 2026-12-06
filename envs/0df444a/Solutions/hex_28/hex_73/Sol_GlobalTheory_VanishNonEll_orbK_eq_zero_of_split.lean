-- Prove2me | solution 1 for GlobalTheory.VanishNonEll.orbK_eq_zero_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:02:31.071487+00:00
-- url     : https://prove2.me/submissions/32e34359-d87b-4931-86ad-2a6c1d11f3c3

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
import Definitions.hex_21.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDvdPowOfAevalEqZero
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCharpolyNotSeparable
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCusp
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_69.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicRealisationHolomorphicMap
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralSimpleAlgebraEmbeddingsConjugate
import Theorems.hex_0b.hex_e9.Thm_GlobalTheory_VanishNonEll_orbK_congr_equiv
import Theorems.hex_cc.hex_a1.Thm_GlobalTheory_VanishNonEll_prodMap_id_eq
import Theorems.hex_d0.hex_0c.Thm_GlobalTheory_VanishNonEll_oTerm_prod_inv
import Theorems.hex_a6.hex_54.Thm_GlobalTheory_VanishNonEll_vol_conj_eq_one_of_separable
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_50.hex_f4.Thm_GlobalTheory_LKCount_OrbKProd_orbK_prod
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.VanishNonEll
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd
namespace GlobalTheory.VanishNonEll
theorem _root_.solution {A : Type} [Group A] (k : Type) [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [T2Space k] (n : ℕ) (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (e : A ≃* GL (Fin n) k × H) (K : Subgroup A) (K₀ : Subgroup (GL (Fin n) k)) (K'' : Subgroup H)
    (h0o : IsOpen (K₀ : Set (GL (Fin n) k))) (h0c : IsCompact (K₀ : Set (GL (Fin n) k)))
    (h1o : IsOpen (K'' : Set H)) (h1c : IsCompact (K'' : Set H)) (hmap : K.map e.toMonoidHom = K₀.prod K'')
    (f₀ : GL (Fin n) k → ℂ) (f'' : H → ℂ) (F : A → ℂ) (hF : ∀ h, F h = f₀ (e h).1 * f'' (e h).2)
    (hbi : ∀ c ∈ K₀, ∀ c' ∈ K₀, ∀ g, f₀ (c * g * c') = f₀ g) (hf'' : ∀ c ∈ K'', ∀ z, f'' (c⁻¹ * z * c) = f'' z)
    (δ : A) (hs : ((e δ).1 : Matrix (Fin n) (Fin n) k).charpoly.Separable)
    (hv : ∀ s ∈ twCent (MonoidHom.id H) (e δ).2, GlobalTheory.LKCount.vol (twCent (MonoidHom.id H) (e δ).2 ⊓ K'')
      ((twCent (MonoidHom.id H) (e δ).2 ⊓ K'').map (MulAut.conj s).toMonoidHom) = 1)
    (h0 : orbK (MonoidHom.id _) K₀ (e δ).1 f₀ = 0) : orbK (MonoidHom.id A) K δ F = 0 := by
  have hFe : (fun z => F (e.symm z)) = fun w : GL (Fin n) k × H => f₀ w.1 * f'' w.2 := by
    funext z; rw [hF, MulEquiv.apply_symm_apply]
  have hf₁ : ∀ c ∈ K₀, ∀ y, f₀ (c⁻¹ * y * MonoidHom.id _ c) = f₀ y :=
    fun c hc y => hbi _ (K₀.inv_mem hc) _ hc y
  have hv₁ := vol_conj_eq_one_of_separable k n (e δ).1 K₀ hs
  rw [orbK_congr_equiv e K δ F]
  · rw [hmap, hFe, ← prodMap_id_eq]
    have := orbK_prod (MonoidHom.id _) (MonoidHom.id H) K₀ K'' (e δ).1 (e δ).2 f₀ f'' continuous_id continuous_id
      h0c h0o h1c h1o hf₁ hf'' hv₁ hv
    rw [h0, zero_mul] at this
    exact this
  · rw [hmap, hFe]
    exact oTerm_prod_inv K₀ K'' (e δ).1 (e δ).2 f₀ f'' h0c h0o h1c h1o hf₁ hf'' hv₁ hv
end GlobalTheory.VanishNonEll
