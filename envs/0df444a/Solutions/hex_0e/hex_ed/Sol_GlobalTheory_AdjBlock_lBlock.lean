-- Prove2me | solution 1 for GlobalTheory.AdjBlock.lBlock
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:30:35.281759+00:00
-- url     : https://prove2.me/submissions/974d7cbf-260d-4dd0-bcbc-8619b29d53da

import Mathlib
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
import Theorems.hex_3a.hex_cb.Thm_GlobalTheory_AdjBlock_lifts_le
import Theorems.hex_7f.hex_ac.Thm_GlobalTheory_AdjBlock_mem_range_adjoint_tw
import Theorems.hex_c5.hex_90.Thm_GlobalTheory_AdjBlock_rows_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
variable {R} {F : Face D A}
theorem solution {s : ℕ} (hC : R.Char F) (hOk : A.fam.Ok s) (hT : HeckeOps R) (hR : HeckeUpRows R) (hL : HeckeUpLifts R)
    (hG : LiftsEquivariant R) : R.LBlock F := by
  exact ⟨fun t x hx => rows_le hC hOk hT hR hG t ((mem_range_adjoint_tw (twAt D.what₂.embLL A.v0) (R.Th t) (R.jX t x)).1 hx),
    fun i t x hx => lifts_le hC hOk hT hL hG i t
      ((mem_range_adjoint_tw (twAt D.what₂.embLL A.v0) (R.thG i t) (R.jV i t x)).1 hx)⟩
