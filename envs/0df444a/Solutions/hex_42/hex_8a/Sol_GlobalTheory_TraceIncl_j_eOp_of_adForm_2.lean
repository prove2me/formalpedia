-- Prove2me | solution 2 for GlobalTheory.TraceIncl.j_eOp_of_adForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:32:54.550922+00:00
-- url     : https://prove2.me/submissions/8e4090c9-1d7d-4307-abf2-2440c6065c16

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Theorems.hex_a5.hex_b2.Thm_GlobalTheory_TraceIncl_e_j_eOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open Formalism.IndefR.Mult Formalism.IndefR.Cx
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
namespace GlobalTheory.TraceIncl
theorem _root_.solution (hW : R.models_HW) (hG : R.thP_thG) (hU : R.LUnif) (i : Fin D.R.m) (t : T0) (ph : ℂ)
    (y : Fin (R.nW i) → D.what₂.LL) (u : (R.HV i t).H) (h0 : adForm R i y = ph • R.thF i t u) :
    (R.FW i).j (sg0 D A) ((R.FW i).eOp (fun g => (idemOf A.X).coeff g) y) = ph • R.thG i t u := by
  have h1 := e_j_eOp R hU i (sg0 D A) y
  unfold adForm at h0
  rw [h0, LinearMap.map_smul, ← hG i t u, ← LinearMap.map_smul] at h1
  exact (hW i _).1 h1
end GlobalTheory.TraceIncl
