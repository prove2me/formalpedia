-- Prove2me | solution 1 for GlobalTheory.IsoCompl.trace_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:46.964576+00:00
-- url     : https://prove2.me/submissions/9bfe3b15-9b6e-41c9-a58a-cd31424e7901

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_74.hex_1f.Thm_GlobalTheory_LatVac_trace_tmul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_0f.hex_94.Thm_GlobalTheory_RatAnnih_tensor_rat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
open GlobalTheory.MixModel
namespace GlobalTheory.IsoCompl
theorem _root_.solution {D : D7} (t : AE D)
    (h : ∀ e : D.host.E, Algebra.trace (AF D.host.F) (AE D) (incA D e * t) = 0) : t = 0 := by
  haveI : Module.Finite D.host.F D.host.E := Module.finite_of_finrank_pos (by rw [D.sp.cm.deg2]; norm_num)
  obtain ⟨e₀, he₀⟩ := GlobalTheory.RatAnnih.tensor_rat t fun e => ⟨0, by rw [map_zero]; exact h e⟩
  by_contra hne
  have he : e₀ ≠ 0 := by
    rintro rfl
    exact hne (by rw [he₀, TensorProduct.tmul_zero])
  have h1 := h e₀⁻¹
  rw [he₀, show incA D e₀⁻¹ = (1 : AF D.host.F) ⊗ₜ[D.host.F] e₀⁻¹ from rfl, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, inv_mul_cancel₀ he, GlobalTheory.LatVac.trace_tmul, one_mul, ← map_one (algebraMap D.host.F D.host.E),
    Algebra.trace_algebraMap, D.sp.cm.deg2] at h1
  have h2 := NumberField.AdeleRing.algebraMap_injective (𝓞 D.host.F) D.host.F (h1.trans (map_zero _).symm)
  norm_num at h2
end GlobalTheory.IsoCompl
