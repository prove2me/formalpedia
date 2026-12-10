-- Prove2me | Definitions.hex_68.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOverTypePrimeFixedPlaceOrConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeOverTypePrimeFixedPlaceOrConj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T11:33:42.231561+00:00
-- url     : https://prove2.me/theorems/68877e45-1cf2-5258-bb23-00a39f701a4c
-- title:
--   Prime Over Type Prime Fixed Place Or Conj
-- statement:
--   Definitions and structural lemmas for Prime Over Type Prime Fixed Place Or Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeOverTypePrimeFixedPlaceOrConj.lean

import Mathlib
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunModel
import Definitions.hex_5e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqPlGwOrIsConjPl
import Definitions.hex_35.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmTypeEmbeddingAtSideDistinctNonconjugate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypePrimesOnto
end GlobalTheory.TypePrimesOnto


