-- Prove2me | Definitions.hex_d6.hex_dc.Def_DynApproxIdx_Main_NativePhaseClockImage
-- name    : DynApproxIdx_Main_NativePhaseClockImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:33:59.281786+00:00
-- url     : https://prove2.me/theorems/d6dc15c8-c59c-5a76-b312-fbfbef3a931c
-- title:
--   The phase clock header in the native controller's physical register file
-- statement:
--   Let the round's scheduled work be the increment in cumulative reclamation. From the deployed supervisor's sweep entry, at most six instructions per reclaimed cell plus 33 instructions reach the next input boundary or the phase-rotation entry. The retired bank loses exactly the scheduled cells, every other bank remains intact, and no prefix increases sparse occupancy. The remaining service quota, role rotation and new scale agree with the abstract clock. The proof also gives the frame for every register outside the sweep and clock scratch registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Current-scale memory accounting and rotation of the three source banks in dynamic phase rebuilding.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage
namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks
/-- The clock state in the deployed supervisor register file. -/
def NativeClockHeader {w} (d : BankConfig w) (s : ReplayController) : Prop :=
  d.cpu.mem Reg.age=BitVec.ofNat w s.age ∧ d.cpu.mem Reg.rounds=BitVec.ofNat w (phaseLength s.baseSize) ∧
  d.cpu.mem Reg.live=BitVec.ofNat w s.roles.live.val ∧ d.cpu.mem Reg.background=BitVec.ofNat w s.roles.background.val ∧
  d.cpu.mem Reg.retired=BitVec.ofNat w s.roles.retired.val ∧ d.cpu.mem Reg.scale=BitVec.ofNat w s.baseSize
end DynApproxIdx.Main.NativeFIFO


