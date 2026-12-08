-- Prove2me | solution 3 for GlobalTheory.Mem.CoordForms.emb_ofLp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:42:42.564216+00:00
-- url     : https://prove2.me/submissions/237e9a2d-3b8a-410d-af31-07be9f3b223c

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_c9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFormsTieOLatTie
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef
open scoped ComplexOrder
open scoped Matrix MatrixOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.CoordForms
variable {K : Type} [Field K] {n : ℕ}
theorem solution (σ : K →+* ℂ) (S : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → K) :
    (emb σ S x).ofLp = S *ᵥ fun i => σ (x i) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold emb; try unfold ofLp; first | rfl | omega | ring | norm_num | simp_all | grind)
