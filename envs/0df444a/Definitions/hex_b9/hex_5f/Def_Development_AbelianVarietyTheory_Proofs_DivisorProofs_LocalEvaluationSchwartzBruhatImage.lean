-- Prove2me | Definitions.hex_b9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImage
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:43:57.330469+00:00
-- url     : https://prove2.me/theorems/b95fa1e0-31f0-57f2-8483-774313124929
-- title:
--   Local Evaluation Schwartz Bruhat Image
-- statement:
--   Definitions and structural lemmas for Local Evaluation Schwartz Bruhat Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEvaluationSchwartzBruhatImage.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
namespace GlobalTheory.ThK.PlaneEvSB
variable {F : Type} [Field F] [NumberField F] {n d d₁ : ℕ}
def pr1 {R : Type} (hd : d = d₁ + 2) (y : Fin n × Fin d → R) : Fin n × Fin d₁ → R :=
  fun q => y ((idx hd).symm (Sum.inl q))
def pr2 {R : Type} (hd : d = d₁ + 2) (y : Fin n × Fin d → R) : Fin n × Fin 2 → R :=
  fun q => y ((idx hd).symm (Sum.inr q))
def glue {R : Type} (hd : d = d₁ + 2) (ab : (Fin n × Fin d₁ → R) × (Fin n × Fin 2 → R)) : Fin n × Fin d → R :=
  fun k => Sum.elim ab.1 ab.2 (idx hd k)
section Top
variable {R : Type} [TopologicalSpace R] (hd : d = d₁ + 2)
end Top
end GlobalTheory.ThK.PlaneEvSB


