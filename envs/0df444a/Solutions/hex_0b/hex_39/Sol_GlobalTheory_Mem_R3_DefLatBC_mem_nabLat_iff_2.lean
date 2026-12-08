-- Prove2me | solution 2 for GlobalTheory.Mem.R3.DefLatBC.mem_nabLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:34.939627+00:00
-- url     : https://prove2.me/submissions/9e582d3e-5c09-43dd-bd6a-08f496afaf8f

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_98.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
theorem solution (x : Fin S.dim → K) :
    x ∈ S.nabLat ↔ ∀ c, (S.basis.equivFun.symm x : S.Cl → S.V) c ∈ S.Nab c := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold S.Cl; try unfold S.V; try unfold S.Nab; first | tauto | simp_all | grind | aesop)
