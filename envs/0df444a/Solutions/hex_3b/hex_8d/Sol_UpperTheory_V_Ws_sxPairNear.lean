-- Prove2me | solution 1 for UpperTheory.V.Ws.sxPairNear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:56:19.314489+00:00
-- url     : https://prove2.me/submissions/5316fc6f-524b-411e-a901-11b7561cdce1

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
import Definitions.hex_7c.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_PdMapAdj
import Definitions.hex_2c.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicMat
import Definitions.hex_c9.hex_51.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpDiagMul
import Definitions.hex_d6.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_PairNear
import Theorems.hex_bf.hex_fd.Thm_UpperTheory_V_Ws_sxAdicMat
import Theorems.hex_de.hex_e7.Thm_UpperTheory_V_Ws_sxPdMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
private theorem tau_nP : ∀ i j : Fin 4, (-2) * (wt i j).1 + (-1) * (wt i j).2 ≤ 0 → wt i j ∉ nP := by decide
private theorem tau_nM : ∀ i j : Fin 4, (-1) * (wt i j).1 + (-2) * (wt i j).2 ≤ 0 → wt i j ∉ nM := by decide
end

set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] {Φ : Fr O Γ} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {a : O →+* Λ} {R : Type} [CommRing R] [Algebra Λ R] [IsCO Λ R] (c : PD Φ.ι Γ (ResidueField Λ)) (Q : PD Φ.ι Γ R), Φ.IsRes ((residue Λ).comp a) c → Φ.Lifts a c Q → ∃ (τ : ℤ × ℤ →+ ℤ) (D : RD Φ R), Φ.Near a τ D ∧ D.r = Q.r ∧ D.Flags Q.n := by
  intro O Γ _ _ _ Φ Λ _ _ a R _ _ _ c Q hc hQ
  have hr : ∀ g i j, res Λ R (Q.r g i j) = c.r g i j := fun g i j => by
    rw [← hQ.red]; rfl
  have hτ : ∃ τ : ℤ × ℤ →+ ℤ, ∀ g i j, i ≠ j → τ (wt i j) ≤ 0 → c.r g i j = 0 := by
    rcases hc.res.shape with h | h
    · exact ⟨lin (-2) (-1), fun g i j hij ht => h.1 g i j hij (tau_nP i j ht)⟩
    · exact ⟨lin (-1) (-2), fun g i j hij ht => h g i j hij (tau_nM i j ht)⟩
  obtain ⟨τ, hτ⟩ := hτ
  refine ⟨τ, ⟨Q.r, grChar Q hQ.pair⟩, ⟨⟨hQ.pair.mult, hQ.pair.kill, hQ.pair.nrm⟩, hQ.cont, fun v i N => ?_,
    fun g i => ?_, fun g i j hij ht => ?_, fun v i s => ?_⟩, rfl,
    ⟨hQ.pair.low, hQ.pair.flag, fun _ _ _ => rfl, fun v i s hs => hQ.pair.mu v s hs i⟩⟩
  · exact ((sxAdicMat (maximalIdeal R) (fun g => Q.r g) hQ.cont).2 (adj (Q.n v)) (Q.n v) i i N).comp_continuous
      continuous_subtype_val
  · exact (hr g i i).trans (hc.res.diag g i)
  · exact (res_eq_zero_iff Λ R _).1 ((hr g i j).trans (hτ g i j hij ht))
  · have h1 := (sxPdMap ((algebraMap Λ R).comp a) (res Λ R : R →+* ResidueField Λ) Q).1 v i s
    rw [hQ.red] at h1
    exact h1.symm.trans (hc.res.char v s s.2 i)
end UpperTheory.V.Ws
