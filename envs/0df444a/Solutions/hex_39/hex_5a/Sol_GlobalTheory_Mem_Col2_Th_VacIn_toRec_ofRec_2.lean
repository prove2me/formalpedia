-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.Th.VacIn.toRec_ofRec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:48:39.433417+00:00
-- url     : https://prove2.me/submissions/d08508c3-1904-42e2-9337-75f1791e10cb

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Th
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
variable {R : Ranks} (H : Host R) {ι : Type} [Fintype ι] (emb : ι → H.E →+* ℂ)
variable (D : D7)
variable {D} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
theorem solution (B : Formalism.L2.Ker.Base D cc δ) : (VacIn.ofRec B).toRec = B := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
