-- Prove2me | Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionDerivativeGlueCommute
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionDerivativeGlueCommute
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:45:13.562433+00:00
-- url     : https://prove2.me/theorems/6cf3d03e-7f2f-5cf5-a537-9a8d3f5cf832
-- title:
--   Extension Derivative Glue Commute
-- statement:
--   Definitions and structural lemmas for Extension Derivative Glue Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtensionDerivativeGlueCommute.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
namespace GlobalTheory.ThK.PlaneCo.Std
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def ratS {n d n₁ d₁ : ℕ} (H : Plane E n n₁) (H' : Plane E d d₁) (u : Matrix (Fin n) (Fin d) E)
    (k : Kc F E d₁ n₁) : F :=
  (bE F E).repr ((planeCoef H * u * (planeCoef H')ᵀ) (posS k.1).1 (posS k.1).2) k.2
def adAt (v : HeightOneSpectrum (𝓞 F)) (x : Fv F v) : AF F := LinearMap.inr F (Ainf F) (Af F) (singleFin v x)
end GlobalTheory.ThK.PlaneCo.Std


