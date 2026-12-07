-- Prove2me | solution 2 for GlobalTheory.InertUnitOrb.unitLat_stable_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:09:45.022006+00:00
-- url     : https://prove2.me/submissions/4a87a948-c4e1-48c7-9d7b-8e3d615a9066

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_08.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLat
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLatticeIsLatticeSelfDualHermitianModelStatement
import Definitions.hex_27.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLatticeStableIffConjIntegralStatement
import Definitions.hex_2c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLatticeEqIffInvMulIntegralStatement
import Definitions.hex_6d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeStandardHermitianStatement
import Definitions.hex_59.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryCentralizerEquivNormOneTorusStatement
import Definitions.hex_7c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerIffIntegralUnitsOfModelStatement
import Definitions.hex_3a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralIndicatorEqFinsumRelIndexStatement
import Definitions.hex_85.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexEqOfMulEquivSubgroupStatement
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertOrbitalIntegralUnitEqLatticeCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_98.hex_81.Thm_GlobalTheory_T_unitLattice_stable_iff_conj_integral
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.UnitLemma GlobalTheory.InertUnitOrb
open GlobalTheory GlobalTheory.InertUnitOrb
open GlobalTheory.UnitLemma
namespace GlobalTheory.InertUnitOrb
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (w : Pl E), ¬ IsSplitAt w → ∀ (K : UQ) (e : K.E ≃+* w.adicCompletion E), (∀ x, e (K.c x) = cj w (e x)) → (∀ x, x ∈ (algebraMap K.O K.E).range ↔ Valued.v (e x) ≤ 1) → ∀ (n : ℕ) (B : InvAlg K) (ψ : B.A ≃ₗ[K.E] (Fin n → K.E)), ∀ (γ : UL n w), (∀ y, ψ (B.g * y) = ((((γ : UL n w) : GLw n w) : Matrix (Fin n) (Fin n) (w.adicCompletion E)).map e.symm) *ᵥ ψ y) → ∀ q : UL n w, ((∀ y ∈ unitLat e B ψ q, B.g * y ∈ unitLat e B ψ q) ↔ q⁻¹ * γ * q ∈ KL n w) := GlobalTheory.T.unitLattice_stable_iff_conj_integral
end GlobalTheory.InertUnitOrb
