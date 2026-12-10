-- Prove2me | Definitions.hex_7e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainFormsRationalIffFrameValues
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainFormsRationalIffFrameValues
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T10:21:50.641282+00:00
-- url     : https://prove2.me/theorems/7ee41458-bb23-5e75-b97d-12f89680b948
-- title:
--   Tuple Chain Forms Rational Iff Frame Values
-- statement:
--   Definitions and structural lemmas for Tuple Chain Forms Rational Iff Frame Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleChainFormsRationalIffFrameValues.lean

import Mathlib
import Definitions.hex_5b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEmbFIff
import Definitions.hex_2b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EWtApply
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TwP
open GlobalTheory.Mem.Col2.RowTie
end GlobalTheory.Mem.Col2.TwP
end


