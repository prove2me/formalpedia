-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq.count5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:27:54.340149+00:00
-- url     : https://prove2.me/submissions/0ef4e379-fe23-44d2-8fc4-e6300cbbf5be

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_27.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_ff
import Theorems.hex_89.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_sumW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
open Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)] [∀ u0, Nonempty (W u0)] {Top Top' : Type}
  [Fintype Top] [Fintype Top'] {m f f' : ℕ} {A : Data U0 W Top m f} {B : Data U0 W Top' m f'} {eT : Top ≃ Top'}
  {eF : Fin f ≃ Fin f'}
variable (h : FieldEq A B eT eF)
include h
namespace Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
theorem _root_.solution (C : Consts) (hA : Count5 A C) : Count5 B C := by
  obtain rfl := h.ff
  intro u0 u
  obtain ⟨h1, h2, h3⟩ := hA u0 u
  have e : ∀ j : Fin m, ∑ ρ, Real.log (A.w u0 j ρ * B.v / Real.pi) = ∑ ρ, Real.log (B.w u0 j ρ * B.v / Real.pi) :=
    fun j => h.sumW u0 j (fun y => Real.log (y * B.v / Real.pi))
  rw [h.v, h.lg, h.La, h.k, h.fT, Finset.sum_congr rfl (fun j _ => by rw [e j])] at h1
  rw [h.fT, h.L] at h2
  rw [h.fT, h.k] at h3
  exact ⟨h1, h2, h3⟩
end Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
