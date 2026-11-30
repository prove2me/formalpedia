-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.restOrdBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:57:52.529631+00:00
-- url     : https://prove2.me/submissions/64bda044-de15-4901-9f43-d19f5eb493d2

import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Theorems.hex_24.hex_c4.Thm_Formalism_MainNotions_flipOneThree_Pf_Ar_sub_le
import Theorems.hex_f6.hex_5a.Thm_Formalism_MainNotions_flipOneThree_Pf_steps_rev
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : RestOrdBound := by
  intro p n' R m lamO c hdom hsmall e he
  obtain ⟨hs1, hs2⟩ := steps_rev R lamO hdom e he
  have hw := R.w_ne
  set wK : R.Kf := algebraMap R.O R.Kf R.w with hwK
  have hle := Ar_sub_le lamO c hsmall
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, (k₀ : ℤ) = ((2 * n' * c : ℕ) : ℤ) - (Ar 1 lamO - Elast lamO) :=
    ⟨(((2 * n' * c : ℕ) : ℤ) - (Ar 1 lamO - Elast lamO)).toNat, Int.toNat_of_nonneg (by linarith)⟩
  constructor
  · rintro _ ⟨h, hh, rfl⟩
    have h1 : wK ^ (-Elast lamO) • h ∈ HL (O := R.O) R.ι R.σ lamO e.src := hs1 _ hh
    refine ⟨R.w ^ k₀ • (wK ^ (-Elast lamO) • h), Submodule.smul_mem _ _ h1, ?_⟩
    show wK ^ (-((2 * n' * c : ℕ) : ℤ)) • (R.w ^ k₀ • (wK ^ (-Elast lamO) • h)) = wK ^ (-Ar 1 lamO) • h
    rw [← algebraMap_smul R.Kf (R.w ^ k₀), map_pow, ← hwK, smul_smul, smul_smul, ← zpow_natCast wK k₀, hk₀,
      ← zpow_add₀ hw, ← zpow_add₀ hw]
    congr 2
    ring
  · rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨wK ^ (((2 * n' * c : ℕ) : ℤ) - Ar 1 lamO) • φ, ?_, ?_⟩
    · intro h hh
      have h1 : wK ^ (-Elast lamO) • h ∈ HLe p R.ι R.σ R.w lamO e := hs2 _ hh
      obtain ⟨a, ha⟩ := hφ _ h1
      refine ⟨R.w ^ k₀ * a, ?_⟩
      rw [map_smul, smul_eq_mul] at ha
      rw [map_mul, ha, map_pow, ← hwK, LinearMap.smul_apply, smul_eq_mul, ← zpow_natCast wK k₀, hk₀, ← mul_assoc,
        ← zpow_add₀ hw]
      congr 2
      ring
    · show wK ^ (-((2 * n' * c : ℕ) : ℤ)) • (wK ^ (((2 * n' * c : ℕ) : ℤ) - Ar 1 lamO) • φ) = wK ^ (-Ar 1 lamO) • φ
      rw [smul_smul, ← zpow_add₀ hw]
      congr 2
      ring
end Formalism.MainNotions.flipOneThree.Pf
