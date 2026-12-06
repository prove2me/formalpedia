-- Prove2me | solution 2 for GlobalTheory.KerDia.SharpPoly.half_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:15.183744+00:00
-- url     : https://prove2.me/submissions/0ced0b77-dcc3-4208-8188-66d73e33860a

import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_16.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SharpMemRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.KerDia
attribute [local instance] GlobalTheory.Mem.Col2.starE
noncomputable section
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.SharpPoly
namespace GlobalTheory.KerDia.SharpPoly
theorem _root_.solution (R : Ranks) : ((((R.t + 1) / 2 : ℕ) : ℤ) : ℚ) = ((R.t : ℚ) + 1) / 2 := by
  obtain ⟨a, ha⟩ := R.t_odd
  have h : (R.t + 1) / 2 = a + 1 := by omega
  rw [h, ha]; push_cast; ring
end GlobalTheory.KerDia.SharpPoly
