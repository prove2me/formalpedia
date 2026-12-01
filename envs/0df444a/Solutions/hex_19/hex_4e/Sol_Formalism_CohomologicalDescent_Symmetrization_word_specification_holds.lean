-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.word_specification_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T04:35:52.721093+00:00
-- url     : https://prove2.me/submissions/597a05a9-d5c9-4da6-b422-dc1d1627ca30

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

theorem solution : WordSpec := by
  intro k V P R _ _ _ _ _ S n g
  have hf : ∀ v w : R × P, Commute (S.f v) (S.f w) := by
    intro v w
    have h := S.comm (Sum.inr v.1) (Sum.inl v.2) (Sum.inr w.1) (Sum.inl w.2)
    simp at h
    exact sub_eq_zero.mp h
  have he : ∀ v w : R × P, Commute (S.e v) (S.e w) := by
    intro v w
    have h := S.comm (Sum.inl v.2) (Sum.inr v.1) (Sum.inl w.2) (Sum.inr w.1)
    simp at h
    exact sub_eq_zero.mp h
  have hperm : (cont g).1.toList.Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList]; simp [cont, Fin.univ_val_map]
  constructor
  · unfold HidaSetting.Fs HidaSetting.Fw
    rw [show (List.ofFn fun s => S.f (g s)) = (List.ofFn g).map S.f by simp [List.map_ofFn]; rfl]
    exact (hperm.map S.f).prod_eq' (List.pairwise_map.mpr (List.Pairwise.imp (fun _ => hf _ _) (List.pairwise_of_forall (fun _ _ => trivial))))
  · unfold HidaSetting.Es HidaSetting.Ew
    rw [show (List.ofFn fun s => S.e (g s)) = (List.ofFn g).map S.e by simp [List.map_ofFn]; rfl]
    exact (hperm.map S.e).prod_eq' (List.pairwise_map.mpr (List.Pairwise.imp (fun _ => he _ _) (List.pairwise_of_forall (fun _ _ => trivial))))

