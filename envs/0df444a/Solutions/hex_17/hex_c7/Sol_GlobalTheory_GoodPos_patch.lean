-- Prove2me | solution 1 for GlobalTheory.GoodPos.patch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:50:59.673759+00:00
-- url     : https://prove2.me/submissions/9c49e183-d6dd-4572-8534-32078f836a69

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionLocallyPrincipal
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_d3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmulColMul
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_d1.hex_47.Thm_GlobalTheory_FinPlLoc_compAt_of_idAt
import Theorems.hex_4e.hex_48.Thm_GlobalTheory_FinPlLoc_mem_idOff_iff
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.GoodPos
variable {D : D7}
namespace GlobalTheory.GoodPos
theorem _root_.solution (S : Finset (Pl D)) (u : Pl D → (AE D)ˣ) (w : (AE D)ˣ) : ∃ μ : (AE D)ˣ,
    (∀ x ∈ S, ∀ a ∈ idAt D (· = x), (μ : AE D) * a = u x * a) ∧ ∀ x, x ∉ S → ∀ a ∈ idAt D (· = x), (μ : AE D) * a = w * a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨w, fun x hx => absurd hx (Finset.notMem_empty x), fun _ _ _ _ => rfl⟩
  | insert y S hy ih =>
    obtain ⟨μ, h1, h2⟩ := ih
    have he := idem_mul_self (D := D) (· = y)
    set e := idem D (· = y) with hedef
    have hk : (e * u y + (1 - e) * μ) * (e * ((u y)⁻¹ : (AE D)ˣ) + (1 - e) * (μ⁻¹ : (AE D)ˣ)) = 1 := by
      have a1 := (u y).mul_inv
      have a2 := μ.mul_inv
      linear_combination (e * e) * a1 + ((1 - e) * (1 - e)) * a2 +
        (2 - (u y : AE D) * (μ⁻¹ : (AE D)ˣ) - (μ : AE D) * ((u y)⁻¹ : (AE D)ˣ)) * he
    have hoff : ∀ x, x ≠ y → ∀ a ∈ idAt D (· = x), e * a = 0 := fun x hx a ha => by
      rw [hedef, ← mem_idOff_iff]
      refine (Submodule.mem_iInf _).2 fun w => RingHom.mem_ker.2 (compAt_of_idAt ha ?_)
      rw [w.2]; exact hx.symm
    have hmv : ∀ x, x ≠ y → ∀ a ∈ idAt D (· = x), (e * u y + (1 - e) * μ) * a = μ * a := fun x hx a ha => by
      linear_combination ((u y : AE D) - μ) * hoff x hx a ha
    refine ⟨Units.mkOfMulEqOne _ _ hk, fun x hx a ha => ?_, fun x hx a ha => ?_⟩
    · change (e * u y + (1 - e) * μ) * a = _
      by_cases hxy : x = y
      · subst hxy
        linear_combination ((u x : AE D) - μ) * (mem_idAt_iff _ a).1 ha
      · rw [hmv x hxy a ha, h1 x ((Finset.mem_insert.1 hx).resolve_left hxy) a ha]
    · change (e * u y + (1 - e) * μ) * a = _
      rw [Finset.mem_insert, not_or] at hx
      rw [hmv x hx.1 a ha, h2 x hx.2 a ha]
end GlobalTheory.GoodPos
