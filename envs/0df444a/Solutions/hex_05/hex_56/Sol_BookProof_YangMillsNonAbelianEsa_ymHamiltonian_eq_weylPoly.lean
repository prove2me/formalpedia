-- Prove2me | solution 1 for BookProof.YangMillsNonAbelianEsa.ymHamiltonian_eq_weylPoly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T21:30:22.38446+00:00
-- url     : https://prove2.me/submissions/62b0ca26-e937-4773-bb2c-c860795d60f8

-- Generated from ChapterYangMillsNonAbelianEsa.lean — solution of BookProof.YangMillsNonAbelianEsa.ymHamiltonian_eq_weylPoly
import Mathlib
import Definitions.hex_59.hex_7b.Def_ChapterYangMillsNonAbelianEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Definitions.hex_21.hex_7e.Def_ChapterDegKatoEsa
import Definitions.hex_41.hex_a8.Def_ChapterHermiteGraphApprox
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsNonAbelianEsa




open MeasureTheory MvPolynomial
open BookProof.FarisLavine BookProof.ScalaronEsa
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgOneParticleCc BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.DegSchrodinger BookProof.DegKatoEsa BookProof.HermiteGraphApprox
open BookProof.TensorCore BookProof.DirectSumEsa BookProof.SecondQuantizationCore
open BookProof.HermiteProductCore
open BookProof.YangMillsHermite

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {D : Submodule ℂ F}
variable {d : ℕ}
variable {d k r : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ) :
    ymHamiltonian (coreRepPoly 99) fabc = weylPoly ymIdx (ymMag fabc) := rfl
