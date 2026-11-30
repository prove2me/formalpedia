-- Prove2me | solution 1 for GlobalTheory.TameInertiaGen.exists_tameGenAt_of_valuationSubring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:24:21.713735+00:00
-- url     : https://prove2.me/submissions/7c78ede3-5a4e-4439-bf07-ec710cab1288

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Theorems.hex_ff.hex_25.Thm_GlobalTheory_TameInertiaGen_exists_topGen
import Theorems.hex_bc.hex_02.Thm_GlobalTheory_TameInertiaGen_exists_nat_gen
import Theorems.hex_98.hex_0c.Thm_GlobalTheory_TameInertiaGen_exists_pow_eq
import Theorems.hex_ba.hex_34.Thm_GlobalTheory_TameInertiaGen_cob_mem_of_zpow
import Theorems.hex_bd.hex_52.Thm_GlobalTheory_TameInertiaGen_tameChar_eq_one
import Theorems.hex_f8.hex_45.Thm_GlobalTheory_TameInertiaGen_isCyclic_range
import Theorems.hex_0d.hex_57.Thm_GlobalTheory_TameInertiaGen_isClosed_preimage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_Gal_isClosed_Ine
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open GlobalTheory GlobalTheory.TameInertiaGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace GlobalTheory.TameInertiaGen
theorem _root_.solution [IsAlgClosure E Ω] (A : ValuationSubring Ω) :
    ∃ γ : G E Ω, TameGenAt A γ := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : IsGalois E Ω := {}
  have : CompactSpace (Ine (F := E) A) := isCompact_iff_compactSpace.1 (isClosed_Ine A).isCompact
  obtain ⟨p, hp0, hp⟩ := exists_nat_gen A
  have hroot : ∀ n : ℕ, ∃ r : Ωˣ, (r : Ω) ^ n.factorial = p := by
    intro n
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : Ω) n.factorial_pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow n.factorial_ne_zero] at hz
      exact hp0 (by exact_mod_cast hz.symm)
    exact ⟨Units.mk0 z hz0, hz⟩
  choose r hr using hroot
  have hvr : ∀ n, A.valuation (p : Ω) = A.valuation (r n : Ω) ^ (n.factorial : ℤ) := fun n => by
    rw [← hr n, map_pow, zpow_natCast]
  obtain ⟨γ, hγ⟩ := exists_topGen (fun n => tameChar (E := E) A n.factorial_ne_zero (hr n))
    (fun n s => isClosed_preimage A _ _ s) (fun n => isCyclic_range A _ _) (fun n σ h => by
      rw [tameChar_eq_one] at h ⊢
      refine cob_mem_of_zpow σ.2 (k := (n + 1 : ℕ)) h ?_
      rw [zpow_natCast, ← pow_left_inj₀ zero_le zero_le n.factorial_ne_zero, ← pow_mul, ← Nat.factorial_succ,
        ← map_pow, ← map_pow, hr, hr])
  refine ⟨γ.1, γ.2, fun σ hσ => ?_⟩
  obtain ⟨h, hh, hw⟩ := hγ ⟨σ, hσ⟩
  set C : Subgroup (G E Ω) :=
    Subgroup.closure (insert γ.1 {σ : G E Ω | ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1}) with hC
  have h1 : h.1 ∈ C.topologicalClosure := by
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_subtype_val ⟨h, hh, rfl⟩)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _) : γ.1 ∈ C) k
  have h2 : h.1⁻¹ * σ ∈ C := by
    refine Subgroup.subset_closure (Set.mem_insert_of_mem _ fun y hy => ?_)
    have halg : IsAlgebraic ℤ y := by
      have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ E Ω
      exact (IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 (Algebra.IsAlgebraic.isAlgebraic y)
    obtain ⟨m, k, hm, hk⟩ := exists_pow_eq A hp0 hp hy halg
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have := cob_mem_of_zpow (y := Units.mk0 y hy) (k := (m.factorial : ℤ) * k) (h⁻¹ * ⟨σ, hσ⟩).2
      ((tameChar_eq_one _ _ _).1 (hw (m + 1))) (by
        rw [Units.val_mk0, ← pow_left_inj₀ zero_le zero_le hm, hk, hvr (m + 1), ← zpow_natCast, ← zpow_mul,
          ← zpow_mul, Nat.factorial_succ]
        congr 1
        push_cast
        ring)
    rw [ValuationSubring.mem_principalUnitGroup_iff, coe_cob] at this
    exact this
  have h3 := C.topologicalClosure.mul_mem h1 (C.le_topologicalClosure h2)
  rw [mul_inv_cancel_left] at h3
  exact h3
end GlobalTheory.TameInertiaGen
