-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.mulVec_mem_eigenspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:55:54.337689+00:00
-- url     : https://prove2.me/submissions/1ca34b35-8376-43a0-ba4e-737758ae90ff

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] {K : Type} [CommRing K] [Algebra O K]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}
namespace GlobalTheory.DetInv.PartShift
theorem _root_.solution (hIP : I * P = ρ e) (hact : ∀ x, ρ' (π x) = P * ρ x * I)
    (hπ : Function.Surjective π) (he : π e = 1) (σ : Λ →+* O) (v : Fin h → K)
    (hv : ∀ a, (ρ a).map (algebraMap O K) *ᵥ v = algebraMap O K (σ (π a)) • v) (a : Λ) :
    (ρ' a).map (algebraMap O K) *ᵥ (P.map (algebraMap O K) *ᵥ v) =
      algebraMap O K (σ a) • (P.map (algebraMap O K) *ᵥ v) := by
  obtain ⟨x, rfl⟩ := hπ a
  have hIPk : I.map (algebraMap O K) * P.map (algebraMap O K) = (ρ e).map (algebraMap O K) := by
    rw [← Matrix.map_mul, hIP]
  have hev : (ρ e).map (algebraMap O K) *ᵥ v = v := by rw [hv, he, map_one, map_one, one_smul]
  calc (ρ' (π x)).map (algebraMap O K) *ᵥ (P.map (algebraMap O K) *ᵥ v)
      = P.map (algebraMap O K) *ᵥ ((ρ x).map (algebraMap O K) *ᵥ
          ((I.map (algebraMap O K) * P.map (algebraMap O K)) *ᵥ v)) := by
        rw [hact]; simp only [Matrix.map_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = _ := by rw [hIPk, hev, hv, Matrix.mulVec_smul]
end GlobalTheory.DetInv.PartShift
