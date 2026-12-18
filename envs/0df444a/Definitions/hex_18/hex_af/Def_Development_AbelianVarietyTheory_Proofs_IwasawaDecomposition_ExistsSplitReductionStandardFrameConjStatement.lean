-- Prove2me | Definitions.hex_18.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitReductionStandardFrameConjStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitReductionStandardFrameConjStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T09:28:52.22116+00:00
-- url     : https://prove2.me/theorems/18afe6f4-0148-5f90-84b1-a2ed598ee32b
-- title:
--   Exists Split Reduction Standard Frame Conj Statement
-- statement:
--   Definitions and structural lemmas for Exists Split Reduction Standard Frame Conj Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSplitReductionStandardFrameConjStatement.lean

import Mathlib
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitReductionStandardFrameConj
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompOfOne
import Definitions.hex_7b.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFrameUnitaryDivisorSplit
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.HeightCounting GlobalTheory.CenFrame
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


