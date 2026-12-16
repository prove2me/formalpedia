-- Prove2me | solution 1 for GlobalTheory.SplitDegOnePow.exists_int_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:31:27.313056+00:00
-- url     : https://prove2.me/submissions/30f133ff-da4f-4952-9399-d1c3459a0d8a

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_b0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NatCastNotMemUnderSq
import Definitions.hex_80.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlacesMul
import Definitions.hex_eb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitDegreeOnePlaceEqExp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open NumberField IsDedekindDomain Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDegOnePow
variable {K : Type} [Field K] [NumberField K]
theorem _root_.solution (N : ℕ) (hN : N ≠ 0) (J : Ideal (𝓞 K)) (hJ : Ideal.absNorm J = N)
    (hinj : ∀ r : ℤ, (r : 𝓞 K) ∈ J → (N : ℤ) ∣ r) (m : 𝓞 K) : ∃ r : ℤ, m - r ∈ J := by
  classical
  have hNJ : ((N : ℕ) : 𝓞 K) ∈ J := by
    have := Ideal.absNorm_mem J
    rw [hJ] at this; exact this
  haveI : NeZero N := ⟨hN⟩
  haveI hchar : CharP (𝓞 K ⧸ J) N := by
    refine ⟨fun x => ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hx
      have := hinj x (by exact_mod_cast hx)
      exact_mod_cast this
    · rintro ⟨d, rfl⟩
      push_cast
      exact J.mul_mem_right _ hNJ
  have hinjf : Function.Injective (ZMod.castHom (dvd_refl N) (𝓞 K ⧸ J)) := ZMod.castHom_injective _
  have hcard : Nat.card (𝓞 K ⧸ J) = N := by
    rw [← hJ, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 K ⧸ J) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hN)
  have hbij : Function.Bijective (ZMod.castHom (dvd_refl N) (𝓞 K ⧸ J)) :=
    hinjf.bijective_of_nat_card_le (by rw [hcard, Nat.card_zmod])
  obtain ⟨z, hz⟩ := hbij.2 (Ideal.Quotient.mk J m)
  refine ⟨(z.val : ℤ), ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hz]
  rw [ZMod.castHom_apply, map_intCast, Int.cast_natCast, ZMod.natCast_val, sub_self]
