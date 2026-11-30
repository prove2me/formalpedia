-- Prove2me | Definitions.hex_b6.hex_42.Def_Freiman_lowerEarlyTerminalPairsTerminal3
-- name    : Freiman_lowerEarlyTerminalPairsTerminal3
-- status  : Definition
-- author  : @tp
-- created : 2026-09-09T13:32:53.094986+00:00
-- url     : https://prove2.me/theorems/b6426fef-f50d-4476-818b-ec3f2c3dce48
-- title:
--   Freiman.lowerEarlyTerminalPairsTerminal3
-- statement:
--   Typed, losslessly transcribed PairsTerminal3 data: exact source goal specifications, conflicting bound pairs or source residual records, with range-checked references. Freiman's Hall ray: Proof report and corrected English text (8 September 2026), pp.120–132, §§ s15:early-residual and s15:terminal-extension; pp.133–139, Proposition l139chain and Appendix app:l139cert. Source: certificates/section15_terminal/geometry_certificate.json:952 records.
-- source:
--   Freiman's Hall ray: Proof report and corrected English text (8 September 2026), pp.120–132, §§ s15:early-residual and s15:terminal-extension; pp.133–139, Proposition l139chain and Appendix app:l139cert. Source: certificates/section15_terminal/geometry_certificate.json:952 records. Lean module: Definitions.Def_Freiman_lowerEarlyTerminalPairsTerminal3.

import Definitions.hex_18.hex_86.Def_Freiman_lowerEarlyTerminalPairsTerminal301
import Definitions.hex_3b.hex_b7.Def_Freiman_lowerEarlyTerminalPairsTerminal302
namespace Freiman
def lowerEarlyTerminalPairsTerminal3 : List LowerEarlyTerminalPair :=
  lowerEarlyTerminalPairsTerminal301 ++ lowerEarlyTerminalPairsTerminal302
end Freiman


