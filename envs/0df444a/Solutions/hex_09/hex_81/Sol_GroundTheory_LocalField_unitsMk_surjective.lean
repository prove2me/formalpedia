-- Prove2me | solution 1 for GroundTheory.LocalField.unitsMk_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:21:54.713952+00:00
-- url     : https://prove2.me/submissions/4ecab8ca-f75a-4e5c-91a2-2a9e825af035

import Mathlib
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDiscreteValuationRing GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.LocalField
theorem _root_.solution {π : 𝒪[K]} (hπ : Irreducible π) (n : ℕ) :
    Function.Surjective (unitsMk π n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro v
    refine ⟨1, ?_⟩
    have : Subsingleton (𝒪[K] ⧸ Ideal.span {π ^ 0}) := by
      rw [pow_zero, Ideal.span_singleton_one]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Subsingleton.elim _ _
  apply IsLocalRing.surjective_units_map_of_local_ringHom _ Ideal.Quotient.mk_surjective
  constructor
  intro a ha
  by_contra h
  have hm : a ∈ 𝓂[K] := (IsLocalRing.mem_maximalIdeal a).2 h
  obtain ⟨b, rfl⟩ := (mem_maximalIdeal_iff_dvd hπ).1 hm
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {π ^ n}) (π * b)) := by
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mul_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hne : Nontrivial (𝒪[K] ⧸ Ideal.span {π ^ n}) := by
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    exact fun hu => hπ.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self π hn.ne') hu)
  exact hnil.not_isUnit ha
end GroundTheory.LocalField
