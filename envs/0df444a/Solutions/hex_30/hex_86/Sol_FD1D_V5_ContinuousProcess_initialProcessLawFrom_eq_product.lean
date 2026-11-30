-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.initialProcessLawFrom_eq_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:30:37.802112+00:00
-- url     : https://prove2.me/submissions/ab0baeea-2f35-4775-a065-ae2b3682ac8d

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (μ₀ : Measure (SpatialState m)) :
    initialProcessLawFrom μ₀ = μ₀.prod noiseLaw :=
  rfl
end FD1D.V5.ContinuousProcess
