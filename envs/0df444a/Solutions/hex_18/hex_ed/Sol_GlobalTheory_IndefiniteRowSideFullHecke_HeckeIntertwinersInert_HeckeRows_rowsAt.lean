-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.HeckeRows.rowsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:28:36.867275+00:00
-- url     : https://prove2.me/submissions/01d1ddd9-0893-41fa-87dd-f068a3ee5653

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Theorems.hex_56.hex_08.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckeIntertwinersInert_eigSum_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
namespace HeckeRows
theorem _root_.solution {R : RealDat D A Ks} (h : HeckeRows R) {I : T → Type} (lab : ∀ t, I t → InertIx R t) :
    RowsAt R lab := by
  obtain ⟨hE, h1, h2, h3, h4⟩ := h
  refine ⟨fun t i => hE t (Sum.map id (lab t) i), h1, fun t i U hU => h2 t (lab t i) U hU, fun i j => h3 _ _, fun p => ?_⟩
  rw [h4 p]
  exact eigSum_comp h3 (Sum.map id (lab A.μ0)) fun x => HasResC A p.1 fun i => x (Sum.inl i)
end HeckeRows
end GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
