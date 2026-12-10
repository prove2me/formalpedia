-- Prove2me | solution 1 for Formalism.L2.DIV.DivisionPackageKernel.pin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:13:32.897333+00:00
-- url     : https://prove2.me/submissions/85655d0c-6725-49e4-a37d-f0af248d8dec

import Mathlib
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Definitions.hex_f6.hex_f5.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeMkF
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_78.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeSel
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.BasicNotions.DV
section Congr
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ} {A3 : FamIn3 D.what₂.LL G Pl0 I0 Ty T m}
  {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ} {X0 : Formalism.BasicNotions.BaseLevelRowSide D}
end Congr
section Sel
open Formalism.MainNotions Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
end Sel
section RowsK
open Formalism.MainNotions Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
private theorem eq_app_of_eq_of_heq {α : Sort*} {β : α → Sort*} {γ : Sort*} (f : ∀ a, β a → γ) {a a' : α} (ha : a = a')
    {x : β a} {y : β a'} (h : HEq x y) : f a x = f a' y := by
  subst ha
  cases h
  rfl
end RowsK
end Formalism.L2.DIV
end
end

set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.BasicNotions.DV
open Formalism.MainNotions Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
namespace Formalism.L2.DIV
namespace DivisionPackageKernel
theorem _root_.solution {R : DivisionRowsKernel ex} {C Cabs : ℝ} (Pt : DivisionPackageKernel R C Cabs) (u : D.what₂.Word) (t : R.P.A3.fam3.base3.Tup)
    (x : Fin (ramDim R.c.W R.c.Ch R.c.hX (R.c.wd (Pt.wU u))) → D.what₂.LL)
    (F : Fin ((R.P.A3.side3 R.P.Ps R.P.ψs Pt.Pk.Zs).nV t) → D.what₂.LL) :
    D.what₂.embLL (colPer R.c.hX (R.c.hP t) R.c.Xg (R.c.ker t (Pt.wU u)) (R.c.hF t (Pt.wU u)) (R.c.hL t) (R.c.ev Pt.Pk.Zs t) x F) =
      D.what₂.perCol u (R.P.I.tup t) (D.jN u (Pt.eNu u x)) (R.P.I.jA t ((rV0 D R.P.A3.A R.P.Ps R.P.ψs t).mulVec F)) := by
  exact (Pt.brTied.dcPt u t x F).trans
    (eq_app_of_eq_of_heq (fun a (v : D.what₂.Amb a) => D.what₂.perCol u a (D.jN u (Pt.eNu u x)) v) (Pt.tupTie t) (Pt.evTie t F))
end DivisionPackageKernel
end Formalism.L2.DIV
