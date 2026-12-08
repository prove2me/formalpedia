-- Prove2me | solution 1 for GlobalTheory.FlatTransLaw.bes_yZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:39:21.810998+00:00
-- url     : https://prove2.me/submissions/4fb6ed7b-01bd-41d8-9932-5b2183cba970

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapFreeEntryTranslationLawsBesselToJaco
import Theorems.hex_cf.hex_81.Thm_GlobalTheory_FlatTransLaw_besselNormalFrame_lineVectorColumn
import Theorems.hex_5d.hex_89.Thm_GlobalTheory_FlatTransLaw_splitComponent_wittZero_besselYZeroPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatTransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (p : Place D k) {ρ : ℕ} {s : k} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
  {B : BesLev D ρ} {FA : Frame k B.A.rank n'} {F₀ : Frame k B.V₀.rank (n' ⊕ Unit)}
  {FV : Frame k B.V.rank (n' ⊕ Fin (c + 1))}
  {J : JacLev D ρ} {G₀ : Frame k J.W₀.rank n} {FW : Frame k J.W.rank (n ⊕ Fin c)}
namespace GlobalTheory.FlatTransLaw
theorem _root_.solution (hB : p.IsBesFrame B s FA FV) (j : Fin (c + 1)) (hj : j.val = ρ) (q : n' ⊕ Fin (c + 1)) (i : Fin ρ) :
    s * (FV.γ * (B.d.j0 ⬝ yZero B.V₀ ρ (vecB B.o B.ζ)).map p.π) q i =
      -((if q = Sum.inr j then 1 else 0) * if i.val + 1 = ρ then 1 else 0) := by
  rw [← besselNormalFrame_lineVectorColumn p hB j hj q, Matrix.mul_apply, mul_assoc, ← mul_neg, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine congrArg (s * ·) (Finset.sum_congr rfl fun t _ => ?_)
  rw [Matrix.map_apply, splitComponent_wittZero_besselYZeroPoint, mul_neg, mul_assoc]
end GlobalTheory.FlatTransLaw
