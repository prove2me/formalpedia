-- Prove2me | solution 1 for GlobalTheory.RealMult.Obj.nonempty_level_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:32:17.547553+00:00
-- url     : https://prove2.me/submissions/b2c52a59-4349-4963-ac9a-26effa8664c1

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Definitions.hex_4b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealMultiplicationUniformizationStatement
import Definitions.hex_5d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionBasisRealMultiplicationStatement
import Definitions.hex_bc.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointDefinedOverBaseStatement
import Definitions.hex_37.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelStructureComplex
import Theorems.hex_cb.hex_d1.Thm_GlobalTheory_RealMult_Obj_toUnit_comp_injective
import Theorems.hex_82.hex_a5.Thm_GlobalTheory_RealMult_Obj_exists_torsion_basis
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_6a.hex_33.Thm_GlobalTheory_HeckePoint_toUnit_comp_injective
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_d1.hex_a0.Thm_GlobalTheory_SS_Dil_tors
import Theorems.hex_7f.hex_ab.Thm_GlobalTheory_T_torsion_point_defined_over_base
import Theorems.hex_46.hex_e0.Thm_GlobalTheory_TorsionPoints_exists_torsion_basis
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.Obj
namespace GlobalTheory.RealMult.Obj
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (N : ℕ),
    1 ≤ N → ∀ X : Obj F 𝔠 (Sp ℂ), Nonempty (X.Level N) := by
  intro F _ _ _ 𝔠 N hN X
  obtain ⟨pt, htor, hinj, hsurj⟩ := exists_torsion_basis F 𝔠 X N hN
  refine ⟨{ pt := pt, tors := htor, inj := ?_, surj := ?_ }⟩
  · intro Ω _ _ t a b h
    apply hinj a b
    apply toUnit_comp_injective t
    rw [MonObj.comp_mul, MonObj.comp_one, ← Category.assoc, ← Category.assoc]
    exact h
  · intro Ω _ _ t y hy
    obtain ⟨z, rfl⟩ := GlobalTheory.T.torsion_point_defined_over_base F 𝔠 X N hN Ω t y hy
    have hz : z ^ N = 1 := by
      apply toUnit_comp_injective t
      rw [MonObj.comp_pow, hy, MonObj.comp_one]
    obtain ⟨a, b, rfl⟩ := hsurj z hz
    exact ⟨a, b, by rw [MonObj.comp_mul]⟩
end GlobalTheory.RealMult.Obj
