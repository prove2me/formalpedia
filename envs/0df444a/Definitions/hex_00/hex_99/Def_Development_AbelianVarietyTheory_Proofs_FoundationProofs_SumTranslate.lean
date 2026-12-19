-- Prove2me | Definitions.hex_00.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumTranslate
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T19:12:05.542417+00:00
-- url     : https://prove2.me/theorems/00994e32-eeac-5f4e-ab7a-3c0963effc22
-- title:
--   Sum Translate
-- statement:
--   Definitions and structural lemmas for Sum Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumTranslate.lean

import Mathlib
import Definitions.hex_1e.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaSystemFixedExponent
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_35.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleHodgeTateZetaClassParams
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_e7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamF
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFROfIsLamF
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFR2
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ChiProj
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_1c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLPowLe
import Definitions.hex_90.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UntwistedRepresentationOrdinaryTriangularShape
import Definitions.hex_53.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShCocQuotCoord
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KumValSubMem
import Definitions.hex_96.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceTUnitSetMuModelSmoothedSb
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4
open scoped Matrix MatrixGroups
namespace GlobalTheory.HTLawZeta
open GlobalTheory.KummerEisensteinGalois GlobalTheory.LambdaValuationPowers
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
def chiVal (ε : Ω →+* ℂ) (j : Ω →+* Qbar l) (lam : (ℕ → Qbar l) →ₗ[Qbar l] Qbar l) (N : ℕ) [NeZero N] (k : ℕ) (χ : ℕ → Qbar l)
    (c d x : ℤ) (m β : ℕ) (t : ℤ) : Qbar l :=
  ∑ δ : (ZMod N)ˣ, (χ (δ : ZMod N).val)⁻¹ * unitVal ε j lam N k c d (x * t * (((δ⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ))
    (t * (((δ⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ)) m β
end GlobalTheory.HTLawZeta
end


