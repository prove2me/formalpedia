-- Prove2me | Definitions.hex_02.hex_85.Def_PrimeEnding_FourChannel_Defs
-- name    : PrimeEnding_FourChannel_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:01:04.025756+00:00
-- url     : https://prove2.me/theorems/0285d2ca-1b9d-5c8f-bd68-2b952161af55
-- title:
--   Four modulo-10 power-residue channels and ending units
-- statement:
--   Define the four character-weighted power-residue channels modulo $10$ and the residue units corresponding to endings $1$, $3$, $7$, and $9$. These notions support exact inversion of character coefficients; residue selection refers to a prime power, not merely its prime base.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: FourChannel.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib
open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction
noncomputable section
namespace PrimeEnding.FourChannel
/-- The four power-residue channels attached to arbitrary character coefficients.
The argument is the prime-power residue itself, not the residue of a prime base. -/
def channelResidual (v : DirichletCharacter ℂ 10 → ℂ) (u : (ZMod 10)ˣ) : ℂ :=
  -(1 / 4) * ∑ χ, χ (u : ZMod 10)⁻¹ * v χ
end PrimeEnding.FourChannel

namespace PrimeEnding.FourChannel
/-- The four allowed last-digit residues, as units modulo 10. -/
def endingOne : (ZMod 10)ˣ := ZMod.unitOfCoprime 1 (by norm_num)
end PrimeEnding.FourChannel

namespace PrimeEnding.FourChannel
def endingThree : (ZMod 10)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
end PrimeEnding.FourChannel

namespace PrimeEnding.FourChannel
def endingSeven : (ZMod 10)ˣ := ZMod.unitOfCoprime 7 (by norm_num)
end PrimeEnding.FourChannel

namespace PrimeEnding.FourChannel
def endingNine : (ZMod 10)ˣ := ZMod.unitOfCoprime 9 (by norm_num)
end PrimeEnding.FourChannel


