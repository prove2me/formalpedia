-- Prove2me | Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCompactOpenLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCompactOpenLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:02:23.814205+00:00
-- url     : https://prove2.me/theorems/8fbcd4c5-6acd-56f9-ade1-ec1e80223f1d
-- title:
--   Levi Compact Open Lift
-- statement:
--   Definitions and structural lemmas for Levi Compact Open Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviCompactOpenLift.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IndLine.LeviK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.IndLine.LeviK
namespace GlobalTheory.IndLine.LeviK
end GlobalTheory.IndLine.LeviK
namespace GlobalTheory.IndLine.LeviK
section Proj
variable {K : Type} [Field K] (c : K →+* K) {d d₁ : ℕ} (J : Matrix (Fin d) (Fin d) K) (J₁ : Matrix (Fin d₁) (Fin d₁) K)
  (ι : Matrix (Fin d) (Fin d₁) K)
def proj : Matrix (Fin d₁) (Fin d) K := (J₁⁻¹)ᵀ * (J * ι.map c)ᵀ
variable {c J J₁ ι}
end Proj
end GlobalTheory.IndLine.LeviK
namespace GlobalTheory.IndLine.LeviK
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Adelic
end GlobalTheory.IndLine.LeviK
namespace GlobalTheory.IndLine.LeviK
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Main
end GlobalTheory.IndLine.LeviK
namespace GlobalTheory.IndLine.LeviK
end GlobalTheory.IndLine.LeviK


