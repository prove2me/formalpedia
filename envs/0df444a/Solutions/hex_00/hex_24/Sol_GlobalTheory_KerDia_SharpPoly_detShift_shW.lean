-- Prove2me | solution 1 for GlobalTheory.KerDia.SharpPoly.detShift_shW
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:54.563816+00:00
-- url     : https://prove2.me/submissions/4d9cbd2e-f43d-4423-a0d1-b89269cfc7d7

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
theorem solution {N : ℕ} (lam : DomWeight N) (c : ℤ) (h : 0 < N) :
    (GlobalTheory.Mem.Col2.shW lam c).detShift = lam.detShift + c := by
  unfold DomWeight.detShift; rw [dif_pos h, dif_pos h]; rfl
