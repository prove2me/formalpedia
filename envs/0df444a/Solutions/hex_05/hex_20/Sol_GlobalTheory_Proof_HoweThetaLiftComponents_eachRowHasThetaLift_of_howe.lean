-- Prove2me | solution 1 for GlobalTheory.Proof.HoweThetaLiftComponents.eachRowHasThetaLift_of_howe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:53:28.029875+00:00
-- url     : https://prove2.me/submissions/c8bddb33-c540-46ba-a8a0-9db16d0004eb

import Mathlib
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_c4.hex_a3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaGramMatrix
import Definitions.hex_cf.hex_e4.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftUniqueness
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweThetaLiftComponents
import Theorems.hex_d0.hex_ec.Thm_GlobalTheory_Proof_HoweThetaLiftComponents_mem_of_orthogonal_others
import Theorems.hex_32.hex_92.Thm_GlobalTheory_Proof_HoweThetaLiftComponents_exists_inner_ne_zero
import Theorems.hex_86.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaGramMatrix_ThetaGramPositiveScalar_eq_zero
import Theorems.hex_8a.hex_fb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaLiftUniqueness_eachRowHasThetaLift_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.HoweThetaLiftComponents
open Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.ThetaExh
namespace GlobalTheory.Proof.HoweThetaLiftComponents
theorem _root_.solution :
    ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N),
      GlobalTheory.IndefiniteRowSideFullHecke.ThetaGramMatrix.ThetaGramPositiveScalar N A → (∀ i, HoweUp N A i) →
      (∀ i, TypeOrth N A i) → GlobalTheory.IndefiniteRowSideFullHecke.ThetaLiftUniqueness.EachRowHasThetaLift N A := by
  intro R H what₂ N A hpos hhowe horth
  rw [GlobalTheory.IndefiniteRowSideFullHecke.ThetaLiftUniqueness.eachRowHasThetaLift_iff]
  rintro i σ ⟨f, hf, hf0⟩
  have hθ : what₂.thetaT (N.mu i) (N.j i) f ≠ 0 := fun h => hf0 (hpos.eq_zero i σ f hf h)
  obtain ⟨P, F, hF, hFf⟩ := exists_inner_ne_zero (A.typeV i) (A.typeV_top i) _ hθ
  refine ⟨P, ⟨f, hf, hθ⟩, fun g hg => ?_⟩
  refine mem_of_orthogonal_others (A.typeV i) (A.typeV_top i) P (fun k hk => horth i k P hk) _
    fun k hk y hy => ?_
  by_contra hne
  exact hk (hhowe i σ k P ⟨g, hg, y, hy, hne⟩ ⟨f, hf, F, hF, hFf⟩)
end GlobalTheory.Proof.HoweThetaLiftComponents
