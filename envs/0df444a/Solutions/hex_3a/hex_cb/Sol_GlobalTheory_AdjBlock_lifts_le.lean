-- Prove2me | solution 1 for GlobalTheory.AdjBlock.lifts_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:24.608114+00:00
-- url     : https://prove2.me/submissions/607ba20a-6c6f-4d8a-bae7-98525d9a59a2

import Mathlib
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
import Theorems.hex_9e.hex_0f.Thm_GlobalTheory_AdjBlock_model_good
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_AdjBlock_proj_lifts
import Theorems.hex_c1.hex_b7.Thm_GlobalTheory_AdjBlock_r_eq
import Theorems.hex_24.hex_8e.Thm_GlobalTheory_AdjBlock_side_le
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
theorem solution {s : ℕ} (hC : R.Char F) (hOk : A.fam.Ok s) (hT : HeckeOps R) (hL : HeckeUpLifts R)
    (hG : LiftsEquivariant R) (i : Fin D.R.m) (t : T) :
    (LinearMap.range (LinearMap.adjoint (R.thG i t))).comap (R.jV i t) ≤ (A.fam.L i t).ZHg A.X := by
  have hrk : (Wc D i).rank = A.r := by
    rw [D.sp.W_rank _ (Nat.le_add_left _ _) i.2, r_eq hC]
  have hn : (A.fam.L i t).n = (Wc D i).rank + (A.fam.L i t).bl.length * (A.fam.L i t).t := by
    rw [hrk]
    show A.r + A.t = A.r + 1 * A.t
    rw [one_mul]
  exact le_inf
    (side_le (R.B.L i t) (R.HV i t) (hC.models.HV i t) (hC.models.jV i t) (hOk.lifts i t).comm (hOk.lifts i t).split
      (q := A.q) (hOk.lifts i t).q_pos (R.B.rankL i) hn (hC.fam.degL i t) (hT.2 i t) (R.thG i t) _ (hL i t))
    (model_good (W := (R.cV i).W) (ι := Bridge.ratF (Vc D i)) (ρ := (R.cV i).coef.ρ)
      (J := (levEnv _ (R.βV i) (R.datVt i t)).J) (χ := (levEnv _ (R.βV i) (R.datVt i t)).χ) (R.B.L i t).pres (R.HV i t) (hC.models.HV i t) (hC.models.jV i t) (hOk.lifts i t).act hOk.irr
      (R.gW i (sg0 D A)) (hG.2 i t) fun y => proj_lifts hC hOk i t y)
