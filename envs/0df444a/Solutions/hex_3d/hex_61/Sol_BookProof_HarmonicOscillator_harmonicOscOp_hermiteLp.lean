-- Prove2me | solution 1 for BookProof.HarmonicOscillator.harmonicOscOp_hermiteLp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T20:44:53.095067+00:00
-- url     : https://prove2.me/submissions/438a3015-29fa-42cc-ba63-5ebfd34ad259

-- Generated from ChapterHarmonicOscillatorEsa.lean — solution of BookProof.HarmonicOscillator.harmonicOscOp_hermiteLp
import Mathlib
import Definitions.hex_a9.hex_d3.Def_ChapterHarmonicOscillatorEsa
import Theorems.hex_18.hex_da.Thm_BookProof_HermiteStrichartzQG_hermiteCoreOp_hermiteLp
import Theorems.hex_04.hex_39.Thm_BookProof_HermiteStrichartzQG_hermiteLp_mem_hermiteCore
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
open BookProof.HarmonicOscillator




open MeasureTheory Polynomial BookProof.HermiteCore BookProof.HermiteStrichartzQG
open BookProof.FarisLavine
open BookProof.HermiteCore

set_option maxHeartbeats 1000000 in
theorem solution (n : ℕ) :
    harmonicOscOp ⟨hermiteLp n, hermiteLp_mem_hermiteCore n⟩
      = ((harmonicSymbol n : ℂ)) • hermiteLp n := hermiteCoreOp_hermiteLp harmonicSymbol n
