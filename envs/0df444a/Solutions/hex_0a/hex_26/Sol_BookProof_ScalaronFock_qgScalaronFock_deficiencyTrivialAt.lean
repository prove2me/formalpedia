-- Prove2me | solution 1 for BookProof.ScalaronFock.qgScalaronFock_deficiencyTrivialAt
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:18:20.486492+00:00
-- url     : https://prove2.me/submissions/cf5faa0a-b4e9-4f6d-9893-bce20cef7465

-- Generated from ChapterScalaronFockEsa.lean — solution of BookProof.ScalaronFock.qgScalaronFock_deficiencyTrivialAt
import Mathlib
import Definitions.hex_1f.hex_4c.Def_ChapterScalaronFockEsa
import Theorems.hex_49.hex_ce.Thm_BookProof_ScalaronFock_fockSmoothPotential_deficiencyTrivialAt
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.ScalaronFock



open Filter Topology MeasureTheory SchwartzMap


open BookProof.FarisLavine BookProof.Starobinsky BookProof.ScalaronEsa
open BookProof.DirectSumEsa BookProof.StoneBridge BookProof.EsaClosure
open BookProof.QuantumGravityDensitized BookProof.ChapterStoneResolvent

noncomputable section

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]

set_option maxHeartbeats 1000000 in
theorem solution (M alpha : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    DeficiencyTrivialAt qgFockCore (qgScalaronFockHamiltonian M alpha) z := fockSmoothPotential_deficiencyTrivialAt _ _ hz
