-- Prove2me | solution 1 for GlobalTheory.T.injective_of_finite_of_ringKrullDim_eq_localDomain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:19:08.59648+00:00
-- url     : https://prove2.me/submissions/3f237859-616a-4796-9737-5e148329547f

import Mathlib
import Definitions.hex_6a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimEqLocalDomain
import Mathlib
import Definitions.hex_80.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfFiniteOfRingKrullDimEqLocalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (B R : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B] [CommRing R] [IsLocalRing R] (ψ : B →+* R), ψ.Finite → ringKrullDim R = ringKrullDim B → Function.Injective ψ := by
  intro B R _ _ _ _ _ _ ψ hf hdim
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hint : ψ.IsIntegral := hf.to_isIntegral
  let I : Ideal B := Ideal.span ({x} : Set B)
  have hI : I ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]; simpa using hx
  let φ : B ⧸ I →+* R := Ideal.Quotient.lift I ψ (fun a ha => hI ha)
  have hφ : φ.IsIntegral := by
    intro r
    obtain ⟨p, hp, h⟩ := hint r
    refine ⟨p.map (Ideal.Quotient.mk I), hp.map _, ?_⟩
    have hc : φ.comp (Ideal.Quotient.mk I) = ψ := RingHom.ext fun a => rfl
    rw [Polynomial.eval₂_map, hc]
    exact h
  have hmono : StrictMono (fun P : PrimeSpectrum R => PrimeSpectrum.comap φ P) := by
    letI := φ.toAlgebra
    intro P Q hPQ
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hPQ ⊢
    obtain ⟨hle, y, hyQ, hyP⟩ := SetLike.lt_iff_le_and_exists.mp hPQ
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hyQ, hyP⟩ (hφ y)
  have h1 : ringKrullDim R ≤ ringKrullDim (B ⧸ I) := Order.krullDim_le_of_strictMono _ hmono
  have hnzd : x ∈ nonZeroDivisors B := mem_nonZeroDivisors_of_ne_zero hx0
  have h2 : ringKrullDim (B ⧸ I) + 1 ≤ ringKrullDim B := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
  have h3 : ringKrullDim B + 1 ≤ ringKrullDim B := by
    calc ringKrullDim B + 1 = ringKrullDim R + 1 := by rw [hdim]
      _ ≤ ringKrullDim (B ⧸ I) + 1 := by gcongr
      _ ≤ _ := h2
  have ht := ringKrullDim_ne_top (R := B)
  have hb := ringKrullDim_ne_bot (R := B)
  generalize ringKrullDim B = d at h3 ht hb
  induction d using WithBot.recBotCoe with
  | bot => exact hb rfl
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact ht rfl
    | coe n =>
      have : ((n+1 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by exact_mod_cast h3
      norm_cast at this
      omega
