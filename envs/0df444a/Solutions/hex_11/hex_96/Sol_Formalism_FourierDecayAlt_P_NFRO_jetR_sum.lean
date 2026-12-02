-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.jetR_sum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:37:16.508611+00:00
-- url     : https://prove2.me/submissions/146753c6-07da-4ee7-9f78-3ca811b9d65a

import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] {U : Set ℂ} {ζ0 : ℂ}
theorem _root_.solution {κ : Type*} (s : Finset κ) {Λ : κ → (ℂ → ℂ) → M} (h : ∀ j ∈ s, JetR U ζ0 (Λ j)) :
    JetR U ζ0 (fun f => ∑ j ∈ s, Λ j f)  := by
  classical
  have h' : ∀ j : s, JetR U ζ0 (Λ j) := fun j => h j j.2
  unfold JetR at h' ⊢
  choose ι inst w L hL using h'
  letI : ∀ j : s, Fintype (ι j) := inst
  refine ⟨Σ n : Fin s.card, ι (s.equivFin.symm n), inferInstance, fun p : (Σ n : Fin s.card, ι (s.equivFin.symm n)) => w (s.equivFin.symm p.1) p.2, fun p : (Σ n : Fin s.card, ι (s.equivFin.symm n)) => L (s.equivFin.symm p.1) p.2, ?_⟩
  intro f hf
  rw [Fintype.sum_sigma]
  show ∑ j ∈ s, Λ j f = ∑ n : Fin s.card, ∑ i : ι (s.equivFin.symm n), L (s.equivFin.symm n) i (wd (w (s.equivFin.symm n) i) f ζ0)
  calc ∑ j ∈ s, Λ j f = ∑ j : s, Λ j f := (Finset.sum_coe_sort s _).symm
    _ = ∑ j : s, ∑ i, L j i (wd (w j i) f ζ0) := Finset.sum_congr rfl (fun j _ => hL j f hf)
    _ = _ := (Equiv.sum_comp s.equivFin.symm (fun j : s => ∑ i, L j i (wd (w j i) f ζ0))).symm

