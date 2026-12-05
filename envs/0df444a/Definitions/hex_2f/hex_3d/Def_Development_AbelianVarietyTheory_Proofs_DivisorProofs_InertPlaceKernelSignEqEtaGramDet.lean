-- Prove2me | Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKernelSignEqEtaGramDet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKernelSignEqEtaGramDet
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T22:53:51.261978+00:00
-- url     : https://prove2.me/theorems/2f3d6a71-2bcd-51fa-81ac-2bbe76f98869
-- title:
--   Inert Place Kernel Sign Eq Eta Gram Det
-- statement:
--   Definitions and structural lemmas for Inert Place Kernel Sign Eq Eta Gram Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceKernelSignEqEtaGramDet.lean

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_ef.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedQuadraticNormsTraceUniformizerFacts
import Definitions.hex_95.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixTraceFormBasisChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
noncomputable section
namespace GlobalTheory.KapLat
open GlobalTheory.UnitLemma
end GlobalTheory.KapLat
namespace GlobalTheory.KapLat
open GlobalTheory.UnitLemma
end GlobalTheory.KapLat


