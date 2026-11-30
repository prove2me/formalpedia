-- Prove2me | solution 1 for BookProof.QgFourierElim.formValue_torsion_elimConfig
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-01T18:43:36.27794+00:00
-- url     : https://prove2.me/submissions/dbe1cf18-3f91-42f2-a9c2-dc9c472198fa

-- Generated from ChapterQgFourierElimination.lean — solution of BookProof.QgFourierElim.formValue_torsion_elimConfig
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Definitions.hex_34.hex_a8.Def_ChapterQgFourierElimForms
open BookProof.QgFourierElim




open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (k : Mom) (z : Fin 3 × Fin 3 → ℂ) (mu nu i : Fin 3) :
    formValue k (torsionF mu nu i) (elimConfig k z)
      = Complex.I * (((k mu : ℤ) : ℂ) * z (nu, i) - ((k nu : ℤ) : ℂ) * z (mu, i)) := by

  rw [formValue_torsion, elimConfig_d, elimConfig_d]
  ring
