-- Prove2me | Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:45:34.180321+00:00
-- url     : https://prove2.me/theorems/db8a70d3-7b2d-5580-8e6c-586fe90a714c
-- title:
--   Weil Representation Pointwise Archimedean Decay Bound
-- statement:
--   Definitions and structural lemmas for Weil Representation Pointwise Archimedean Decay Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationPointwiseArchimedeanDecayBound.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_18.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepFinitePeriodicityPolynomialHeightStatement
import Definitions.hex_5a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordActionSquareIntegrableBoundStatement
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundPeriodicSchwartzStatement
import Definitions.hex_31.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddNormPowLeSumLinearFormPowStatement
import Definitions.hex_43.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanDecayOperatorApplyMemAdelicSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
namespace GlobalTheory.ArchDecay
end GlobalTheory.ArchDecay


