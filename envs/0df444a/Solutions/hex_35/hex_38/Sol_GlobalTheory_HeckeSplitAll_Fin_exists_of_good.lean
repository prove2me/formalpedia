-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.Fin.exists_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:15:31.687224+00:00
-- url     : https://prove2.me/submissions/cdb8797b-a8db-4feb-953e-cacbe60955d7

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Theorems.hex_d2.hex_8f.Thm_GlobalTheory_HeckeSplitAll_Fin_mul_part_inv
import Theorems.hex_18.hex_51.Thm_GlobalTheory_HeckeSplitAll_Fin_mem_grpH_of_good
import Theorems.hex_c7.hex_46.Thm_GlobalTheory_HeckeSplitAll_Fin_exists_fin_idem
import Theorems.hex_b1.hex_49.Thm_GlobalTheory_HeckeSplitAll_Fin_map_mix_zero
import Theorems.hex_cb.hex_dc.Thm_GlobalTheory_HeckeSplitAll_Fin_map_mix_one
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Fin
open GlobalTheory.IdemSupport
variable {D : D7} {Φ : AE D →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E}
namespace GlobalTheory.HeckeSplitAll.Fin
theorem _root_.solution (hΦ : Comp D Φ) {N : ℕ} (hN : 0 < N) {B : Set (HeightOneSpectrum (𝓞 D.host.E))}
    (hB : B.Finite) (hB1 : ∀ P ∈ B, cP P ≠ P) (x : (AE D)ˣ)
    (h : ∀ Q ∉ B, Valued.v (Φ x Q) = 1 ∧ Valued.v (Φ x Q - 1) ≤ Valued.v (N : Q.adicCompletion D.host.E)) :
    ∃ z : (AE D)ˣ, finPart D (z : AE D) = 1 ∧ x * z⁻¹ ∈ grpH D N := by
  obtain ⟨f, hf, hf0, hf1, hf2⟩ := exists_fin_idem hΦ
  have h3 : part hf x ∈ grpH D N := by
    refine mem_grpH_of_good hΦ hN hB hB1 _ (map_mix_zero _ hf0 _) fun Q hQ => ?_
    have : Φ (part hf x : (AE D)ˣ) = Φ x := (map_mix_one Φ hf2 _).1
    rw [this]
    exact h Q hQ
  refine ⟨x * (part hf x)⁻¹, ?_, ?_⟩
  · rw [mul_part_inv]
    exact (map_mix_one _ hf1 _).2
  · rwa [mul_inv, inv_inv, mul_inv_cancel_left]
end GlobalTheory.HeckeSplitAll.Fin
