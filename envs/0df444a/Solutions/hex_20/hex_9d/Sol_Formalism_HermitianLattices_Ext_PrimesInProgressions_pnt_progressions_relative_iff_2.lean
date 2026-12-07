-- Prove2me | solution 2 for Formalism.HermitianLattices.Ext.PrimesInProgressions.pnt_progressions_relative_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:10:38.620499+00:00
-- url     : https://prove2.me/submissions/87ac8ab9-d070-4a5d-94d9-25bf964b6304

import Definitions.hex_87.hex_d7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTFinal
import Definitions.hex_8c.hex_41.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqFinal
import Definitions.hex_c1.hex_40.Def_Formalism_GL3MeanSquares_PrimePairOfPrimeNumberTheoremInProgressions
import Definitions.hex_00.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions
theorem solution : Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds.PNTAPRelW ↔ Formalism.HermitianLattices.PrimeNumberTheoremConsequences.PNTAPRelW := by 
  exact Iff.rfl
