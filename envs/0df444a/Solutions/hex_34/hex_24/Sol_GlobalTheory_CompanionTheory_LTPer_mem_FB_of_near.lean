-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.mem_FB_of_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:56:56.964722+00:00
-- url     : https://prove2.me/submissions/1fd8fb8a-c0c8-4db1-a7b8-3500c09098fe

import Mathlib
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS
import Definitions.hex_4e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatSFiniteSpan
import Definitions.hex_55.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicSumExists
import Definitions.hex_ab.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TchNeMulOfPowEq
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_b3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFBOfNear
import Theorems.hex_4b.hex_34.Thm_GlobalTheory_CompanionTheory_LTPer_keyL
import Theorems.hex_84.hex_3c.Thm_GlobalTheory_CompanionTheory_LTPer_ker_thB_eq
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup
import Theorems.hex_54.hex_20.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_mem_maximalIdeal_pow_of_forall_sub_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer
namespace GlobalTheory.CompanionTheory.LTPer
theorem _root_.solution {l : ℕ} [Fact l.Prime] (S : Subring (Formalism.Per6.BdRp l)) (T : Finset (Formalism.Per6.BdRp l))
    (hS : ∀ s ∈ S, ∃ a : Formalism.Per6.BdRp l → Wl l, s = ∑ t ∈ T, t * wB l (a t)) (k : ℕ)
    (x : Formalism.Per6.BdRp l) (h : ∀ m : ℕ, ∃ s ∈ S, x - (l : Formalism.Per6.BdRp l) ^ m * s ∈ FB l k) :
    x ∈ FB l k := by
  choose cf af hcf using fun t : Formalism.Per6.BdRp l => keyL t k
  set c := T.sup cf with hc
  have hT : ∀ t ∈ T, (l : Formalism.Per6.BdRp l) ^ c * t -
      wB l ((l : Wl l) ^ (c - cf t) * af t) ∈ FB l k := by
    intro t ht
    have hle : cf t ≤ c := Finset.le_sup ht
    have e : (l : Formalism.Per6.BdRp l) ^ c * t - wB l ((l : Wl l) ^ (c - cf t) * af t) =
        (l : Formalism.Per6.BdRp l) ^ (c - cf t) * ((l : Formalism.Per6.BdRp l) ^ cf t * t - wB l (af t)) := by
      rw [map_mul, map_pow, map_natCast, mul_sub, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [e]
    exact Ideal.mul_mem_left _ _ (hcf t)
  have hSa : ∀ s ∈ S, ∃ a : Wl l, (l : Formalism.Per6.BdRp l) ^ c * s - wB l a ∈ FB l k := by
    intro s hs
    obtain ⟨a, rfl⟩ := hS s hs
    refine ⟨∑ t ∈ T, (l : Wl l) ^ (c - cf t) * af t * a t, ?_⟩
    rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun t ht => ?_
    have e : (l : Formalism.Per6.BdRp l) ^ c * (t * wB l (a t)) -
        wB l ((l : Wl l) ^ (c - cf t) * af t * a t) =
        ((l : Formalism.Per6.BdRp l) ^ c * t - wB l ((l : Wl l) ^ (c - cf t) * af t)) * wB l (a t) := by
      rw [map_mul (wB l) _ (a t)]; ring
    rw [e]
    exact Ideal.mul_mem_right _ _ (hT t ht)
  have hm : FB l k = IsLocalRing.maximalIdeal (Formalism.Per6.BdRp l) ^ k := by rw [FB, ker_thB_eq]
  rw [hm]
  refine GroundTheory.PAdicHodge.IsPerfectoidField.mem_maximalIdeal_pow_of_forall_sub_mem (K := ℂ_[l]) (p := l)
    fun M => ?_
  obtain ⟨s, hs, hx⟩ := h (M + c)
  obtain ⟨a, ha⟩ := hSa s hs
  refine ⟨a, ?_⟩
  rw [← hm]
  have e : x - (l : Formalism.Per6.BdRp l) ^ M * GroundTheory.PAdicHodge.wittToBDeRhamPlus _ l a =
      (x - (l : Formalism.Per6.BdRp l) ^ (M + c) * s) +
        (l : Formalism.Per6.BdRp l) ^ M * ((l : Formalism.Per6.BdRp l) ^ c * s - wB l a) := by
    rw [pow_add, wB]; ring
  rw [e]
  exact add_mem hx (Ideal.mul_mem_left _ _ ha)
end GlobalTheory.CompanionTheory.LTPer
