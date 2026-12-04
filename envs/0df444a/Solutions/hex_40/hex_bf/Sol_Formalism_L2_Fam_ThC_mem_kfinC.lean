-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.mem_kfinC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:18:52.247915+00:00
-- url     : https://prove2.me/submissions/6bfb0738-8aba-451b-b742-f71cf8f1fa46

import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Theorems.hex_f7.hex_35.Thm_Formalism_L2_Fam_ThC_annOp_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (h0 : FockCxEx D) (hA : PolAdd ψ) {V W : HSp D} (a : V.rank ≠ W.rank) (b : V.SigOK) (c : W.SigOK)
    (Φ : schC ψ V W) : Φ ∈ kfinC ψ V W ↔ IsPolFock ψ (th0 D) V W (cptC V) (cptC W) Φ.1 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    obtain ⟨J, hJ⟩ := h0 V W a b c
    exact ⟨J, hJ, 0, fun _ _ => rfl⟩
  | add x y _ _ hx hy => exact hA V W a b c _ _ x.2 y.2 hx hy
  | smul r x _ hx =>
    obtain ⟨J, hJ, N, hN⟩ := hx
    refine ⟨J, hJ, N, fun Ls hL => ?_⟩
    have e : ∀ l : List (ℝ →+ WA V W), l.foldr (fun L g => annOp ψ V W J L g) (r • x.1) =
        r • l.foldr (fun L g => annOp ψ V W J L g) x.1 := fun l => by
      induction l with
      | nil => rfl
      | cons L l ih => rw [List.foldr_cons, List.foldr_cons, ih, annOp_smul]
    exact (e _).trans (by rw [hN Ls hL, smul_zero])
end Formalism.L2.Fam.ThC
