-- Prove2me | Definitions.hex_29.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBasisOfUnitaryFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBasisOfUnitaryFrameStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:21:29.126169+00:00
-- url     : https://prove2.me/theorems/2925451d-f8d9-5238-bc7a-2532b3a85509
-- title:
--   Symplectic Basis Of Unitary Frame Statement
-- statement:
--   Definitions and structural lemmas for Symplectic Basis Of Unitary Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticBasisOfUnitaryFrameStatement.lean

import Mathlib
import Definitions.hex_b5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBasisOfUnitaryFrame
import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus


