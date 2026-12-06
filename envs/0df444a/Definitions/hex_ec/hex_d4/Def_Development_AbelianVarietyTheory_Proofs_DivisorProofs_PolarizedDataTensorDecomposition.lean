-- Prove2me | Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:50:33.40618+00:00
-- url     : https://prove2.me/theorems/ecd477f6-e460-5786-b2ec-fb2b49a2d720
-- title:
--   Polarized Data Tensor Decomposition
-- statement:
--   Definitions and structural lemmas for Polarized Data Tensor Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
namespace GlobalTheory.ThK.SoPolSplit
end GlobalTheory.ThK.SoPolSplit
namespace GlobalTheory.ThK.SoPolSplit
variable {F : Type} [Field F] [NumberField F]
def finPart {κ : Type} (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) (x : κ → AF F) : ℂ :=
  ∏ᶠ v, φ v fun i => evFin F v (x i)
def glue {κ : Type} (a : κ → mixedEmbedding.mixedSpace F) (y : κ → AF F) : κ → AF F :=
  fun i => (show Ainf F × Af F from
    ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (a i), (y i).2))
end GlobalTheory.ThK.SoPolSplit
namespace GlobalTheory.ThK.SoPolSplit
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.ThK.SoPolSplit


