-- Prove2me | solution 1 for GlobalTheory.FlatTransLaw.up_eq_extY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:31:29.215098+00:00
-- url     : https://prove2.me/submissions/886cf84c-3321-4641-80d2-1b260dd09cf4

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapFreeEntryTranslationLawsBesselToJaco
import Theorems.hex_95.hex_8b.Thm_GlobalTheory_FlatTransLaw_bes_X
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_FlatTransLaw_bes_zero
import Theorems.hex_08.hex_96.Thm_GlobalTheory_FlatTransLaw_up_mul_eq_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext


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
theorem _root_.solution (hC : p.IsCoreFrame B s FA F₀) (hB : p.IsBesFrame B s FA FV) (r : n ⊕ Fin c) (j : Fin (c + 1))
    (hj : ρ < j.val) (a : k) : p.up FV FW (Matrix.single r (Sum.inr j) a) =
      B.d.extY J.W (p.up FV FW (Matrix.single r (Sum.inr j) a) ⬝ B.d.jY) := by
  rw [HypDec.extY_apply]
  refine B.d.mat_ext ?_ ?_ ?_
  · rw [Matrix.mul_assoc _ B.d.pY, HypDec.pY_jX, Matrix.mul_zero]
    exact up_mul_eq_zero p _ _ _ _ (bes_X p hB _ fun j' h => by cases h; exact hj.le)
  · rw [Matrix.mul_assoc _ B.d.pY, HypDec.pY_j0, Matrix.mul_zero]
    exact up_mul_eq_zero p _ _ _ _ (bes_zero p hC hB j hj)
  · rw [Matrix.mul_assoc _ B.d.pY, HypDec.pY_jY, Matrix.mul_one]
end GlobalTheory.FlatTransLaw
