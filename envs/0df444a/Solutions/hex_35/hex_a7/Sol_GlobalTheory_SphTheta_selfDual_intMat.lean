-- Prove2me | solution 1 for GlobalTheory.SphTheta.selfDual_intMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:29.334654+00:00
-- url     : https://prove2.me/submissions/0bd68fbc-4839-477c-85e1-f9105dc639c7

import Mathlib
import Definitions.hex_ad.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalThetaInertPlace
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Theorems.hex_d8.hex_fa.Thm_GlobalTheory_SphTheta_exists_pairing_single_ne
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SphTheta
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable {ϖ : L} {σ : L →+* L} {q : ℕ} {δ : L} {ψ : AddChar L ℂ} {n n' : ℕ}
namespace GlobalTheory.SphTheta
theorem _root_.solution (hU : IsUnramInv ϖ σ q) (h2 : Valued.v (2 : L) = 1) (hδ : Valued.v δ = 1)
    (hψ0 : ∀ a ∈ intL L, σ a = a → ψ a = 1) (hψ : ∃ a ∈ intL L, σ a = a ∧ ψ (ϖ⁻¹ * a) ≠ 1) :
    SelfDual (pairing σ δ ψ) (intMat L (Fin n') (Fin n)) := by
  have hs : ∀ a ∈ intL L, σ a ∈ intL L := fun a ha => mem_intL.2 ((hU.2.1 a).trans_le ha)
  refine fun x => ⟨fun hx y hy => ?_, fun h i j => ?_⟩
  · have : δ * ∑ i, ∑ j, x i j * σ (y i.rev j.rev) ∈ intL L :=
      mul_mem (mem_intL.2 hδ.le) (sum_mem fun i _ => sum_mem fun j _ => mul_mem (hx i j) (hs _ (hy _ _)))
    exact hψ0 _ (add_mem this (hs _ this)) (by rw [map_add, hU.1, add_comm])
  · by_contra hx
    obtain ⟨u, hu, hne⟩ := exists_pairing_single_ne hU h2 hδ hψ x hx
    refine hne (h _ fun i' j' => ?_)
    rw [Matrix.single_apply]
    split_ifs
    exacts [hu, zero_mem _]
end GlobalTheory.SphTheta
