-- Prove2me | solution 1 for GlobalTheory.StdFrameCong.signAt_mem_Umax
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:13:10.113108+00:00
-- url     : https://prove2.me/submissions/8d09a148-f5f2-4b61-999d-a228b3d367cc

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (j : Fin n) : ofUnitary (signAt (A := AL E) j) (signAt_unitary j) ∈ Umax E n := by
  intro a b
  show signAt j a b ∈ ALint E
  by_cases hab : a = b
  · subst hab
    by_cases haj : a = j
    · simp [signAt, haj, neg_mem, one_mem]
    · simp [signAt, haj, one_mem]
  · simp [signAt, hab, zero_mem]
