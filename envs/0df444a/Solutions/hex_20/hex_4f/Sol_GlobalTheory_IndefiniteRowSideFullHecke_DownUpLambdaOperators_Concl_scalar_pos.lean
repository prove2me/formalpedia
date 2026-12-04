-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators.Concl.scalar_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:18.903282+00:00
-- url     : https://prove2.me/submissions/64165eb6-740c-4442-ad47-261eb59c81bc

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField IsDedekindDomain
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators
namespace Concl
theorem _root_.solution {R : RealDat D A Ks} (h : Concl R) (t : T) (c : Eig D) :
    ∃ l : ℝ, 0 < l ∧ ∀ x ∈ partE R c, dnUp R t x = (l : ℂ) • x := by
  obtain ⟨lam, hpos, -, κ, hκ, hK⟩ := h
  exact ⟨_, mul_pos hκ (Finset.prod_pos fun j _ => hpos t j c), hK t c⟩
end Concl
end GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators
