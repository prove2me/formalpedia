-- Prove2me | Definitions.hex_4f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeCongruenceSubgroups
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeCongruenceSubgroups
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:33:18.513105+00:00
-- url     : https://prove2.me/theorems/4f904bca-47d5-51b5-8493-e26a6a3f2395
-- title:
--   Self Dual Lattice Congruence Subgroups
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice Congruence Subgroups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeCongruenceSubgroups.lean

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_43.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HatKMConjImp
import Definitions.hex_74.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryWithDeterminantStatement
import Definitions.hex_2a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitaryStatement
import Definitions.hex_fb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceIffCompletionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.UCls.KGrp
open scoped ENNReal TensorProduct


