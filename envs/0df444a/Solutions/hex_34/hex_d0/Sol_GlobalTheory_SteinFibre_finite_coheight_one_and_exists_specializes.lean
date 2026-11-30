-- Prove2me | solution 1 for GlobalTheory.SteinFibre.finite_coheight_one_and_exists_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:17.877134+00:00
-- url     : https://prove2.me/submissions/ce696d13-fd41-4bc9-9408-b2e1bd881614

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_d7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFinite
import Theorems.hex_19.hex_45.Thm_GlobalTheory_SteinFibre_mem_under_fromSpec_iff
import Theorems.hex_cb.hex_4d.Thm_GlobalTheory_SteinFibre_genericPoint_mem_basicOpen
import Theorems.hex_a8.hex_c0.Thm_GlobalTheory_SteinFibre_coheight_ne_zero_of_mem_under
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_SteinFibre_mem_under_iff
import Theorems.hex_16.hex_9c.Thm_GlobalTheory_SteinFibre_under_le_of_specializes
import Theorems.hex_73.hex_5c.Thm_GlobalTheory_ZH_finite_notMem_coheight_le_one
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution (X : Scheme.{0}) [IsIntegral X] [IsNoetherian X]
    [Ring.DimensionLEOne Γ(X, ⊤)] (P : Ideal Γ(X, ⊤)) (t : Γ(X, ⊤)) (hP : P.IsMaximal)
    (htP : t ∈ P) (ht : t ≠ 0) :
    {z : X | under z = P ∧ Order.coheight z = 1}.Finite ∧
      ∀ x : X, under x = P → ∃ z : X, under z = P ∧ Order.coheight z = 1 ∧ z ⤳ x := by
  constructor
  · have hne : ((X.basicOpen t : X.Opens) : Set X).Nonempty :=
      ⟨genericPoint X, genericPoint_mem_basicOpen t ht⟩
    refine (GlobalTheory.ZH.finite_notMem_coheight_le_one (X.basicOpen t) hne).subset ?_
    rintro z ⟨hz, h1⟩
    refine ⟨fun hb => ?_, h1.le⟩
    rw [X.mem_basicOpen t z trivial] at hb
    exact (mem_under_iff z t).1 (hz ▸ htP) hb
  · intro x hx
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    haveI : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
    obtain ⟨y, rfl⟩ : x ∈ Set.range hW.fromSpec := by rw [hW.range_fromSpec]; exact hxW
    set tW := X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t with htW
    have hty : tW ∈ y.asIdeal := (mem_under_fromSpec_iff hW y hxW t).1 (hx ▸ htP)
    haveI : y.asIdeal.IsPrime := y.isPrime
    obtain ⟨q, hqmin, hqy⟩ := Ideal.exists_minimalPrimes_le
      (I := Ideal.span {tW}) (J := y.asIdeal) ((Ideal.span_singleton_le_iff_mem _).2 hty)
    haveI hqp : q.IsPrime := hqmin.1.1
    let z : Spec Γ(X, W) := ⟨q, hqp⟩
    have hzW : hW.fromSpec z ∈ W := by
      rw [← SetLike.mem_coe, ← hW.range_fromSpec]; exact ⟨z, rfl⟩
    have htq : t ∈ under (hW.fromSpec z) :=
      (mem_under_fromSpec_iff hW z hzW t).2 (hqmin.1.2 (Ideal.mem_span_singleton_self tW))
    have hsp : hW.fromSpec z ⤳ hW.fromSpec y :=
      ((PrimeSpectrum.le_iff_specializes z y).1 hqy).map hW.fromSpec.continuous

    have hle : Order.coheight (hW.fromSpec z) ≤ 1 := by
      letI : Algebra Γ(X, W) (X.presheaf.stalk (hW.fromSpec z)) :=
        X.presheaf.algebra_section_stalk ⟨_, hzW⟩
      haveI : IsLocalization.AtPrime (X.presheaf.stalk (hW.fromSpec z)) q :=
        hW.isLocalization_stalk' z hzW
      have e := IsLocalization.AtPrime.ringKrullDim_eq_height q (X.presheaf.stalk (hW.fromSpec z))
      rw [ringKrullDim_stalk_eq_coheight] at e
      have hk : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hqmin
      have : ((Order.coheight (hW.fromSpec z) : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := by
        rw [e]; exact_mod_cast hk
      exact_mod_cast this
    have h1 : Order.coheight (hW.fromSpec z) = 1 :=
      le_antisymm hle (ENat.one_le_iff_ne_zero.2 (coheight_ne_zero_of_mem_under ht htq))

    have hne : under (hW.fromSpec z) ≠ ⊥ := fun h => ht (by simpa [h] using htq)
    have hmax : (under (hW.fromSpec z)).IsMaximal :=
      Ring.DimensionLEOne.maximalOfPrime hne inferInstance
    have hzP : under (hW.fromSpec z) = P :=
      hmax.eq_of_le hP.ne_top (hx ▸ under_le_of_specializes hsp)
    exact ⟨_, hzP, h1, hsp⟩
end GlobalTheory.SteinFibre
