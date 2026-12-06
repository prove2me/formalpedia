-- Prove2me | solution 1 for GlobalTheory.ThetaMove.mUof_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:25:26.313896+00:00
-- url     : https://prove2.me/submissions/df652801-acd3-4a93-a3f8-7b9281af0c42

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerOComponents
import Definitions.hex_dc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmulMemLocPPerO
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_e6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatMulIntegral
import Definitions.hex_96.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqProdLocP
import Definitions.hex_f4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CrdSurjective
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
import Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsTransvSurjInv
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiIndEqInter
import Definitions.hex_f4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SignedLiftWEq
import Definitions.hex_05.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatSumReindexOfLeSup
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitOfConjPNe
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_8c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnderEqIffMapLe
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_b8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemMulLatIff
import Theorems.hex_d2.hex_e4.Thm_Formalism_L2_DIV_mem_kills
import Theorems.hex_04.hex_fc.Thm_GlobalTheory_HeckeSplit_val_eq_inv_of_split
import Theorems.hex_6c.hex_a1.Thm_GlobalTheory_ThetaMove_BadPrimes_bad_primes
import Theorems.hex_88.hex_ab.Thm_GlobalTheory_UnifConj_unifVal_conj
import Theorems.hex_e9.hex_40.Thm_P2M_GlobalTheory_ThetaMove_split_of_conj_ne__2b1727c9e1b5
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Moves2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Moves2
end Formalism.L2.Col
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
theorem solution {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (u : Pr.Word) (σ₀ : X.K →+* ℂ)
    (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.FromHecke W σ₀) (hsel : IsSel X sel) (hT : Pr.T u ∈ S) (hg : ∀ k, Pr.g k ∈ S)
    (i : ℕ) (hi : i < R.m) (P : HeightOneSpectrum (𝓞 X.E)) (hP : P ∈ Pr.vT u) :
    mUof Ch mu i (conjPrime₂ P) = (mUof Ch mu i P)⁻¹ := by
  classical
  have hPS : P ∈ Sall sel mu u := Finset.mem_union_left _ hP
  obtain ⟨h1, -, -, h4⟩ := GlobalTheory.ThetaMove.BadPrimes.bad_primes X Pr sel S mu u hX hPr hsel hT hg P hPS
  have hne : conjPrime₂ P ≠ P := fun e => h1 (e.symm ▸ hPS)
  have hTP := h4.2 hP
  have hv := (GlobalTheory.ThetaMove.split_of_conj_ne₂ X P (P.under (𝓞 X.F)) hX hne rfl).1
  have hTc : ((Pr.T u : ℕ) : 𝓞 X.E) ∈ (conjPrime₂ P).asIdeal := by
    rw [mem_conjP, map_natCast]
    exact hTP
  have hgT : ∀ Q : HeightOneSpectrum (𝓞 X.E), ((Pr.T u : ℕ) : 𝓞 X.E) ∈ Q.asIdeal → ∀ k, ((Pr.g k : ℕ) : 𝓞 X.E) ∉ Q.asIdeal := by
    intro Q hQ k hk
    have hc : IsCoprime ((Pr.T u : ℕ) : 𝓞 X.E) ((Pr.g k : ℕ) : 𝓞 X.E) :=
      Nat.Coprime.cast ((Nat.coprime_primes (hPr.T_prime u) (hPr.g_prime k)).2 (hPr.T_ne_g u k))
    obtain ⟨x, y, hxy⟩ := hc
    exact Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hxy ▸ add_mem (Q.asIdeal.mul_mem_left _ hQ) (Q.asIdeal.mul_mem_left _ hk)))
  obtain ⟨m0, eta, ht⟩ := hCh
  have e1 : Ch.muVal ⟨i, hi⟩ (conjPrime₂ P) = (Ch.muVal ⟨i, hi⟩ P)⁻¹ := by
    have h5 := GlobalTheory.HeckeSplit.val_eq_inv_of_split X.F X.E (m0 ⟨i, hi⟩) _ P (conjPrime₂ P) (ht.mu0 _).triv ((ht.mu0 _).unr _ (hgT _ hTP))
      ((ht.mu0 _).unr _ (hgT _ hTc)) hne.symm hv
    apply Units.ext
    apply σ₀.injective
    rw [ht.muVal _ _ (hgT _ hTc), h5, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, ht.muVal _ _ (hgT _ hTP)]
  have hplc : Formalism.EigenvalueLevelCeiling.plc (P.under (𝓞 X.F)) = Pr.T u := by
    have h6 : ((Pr.T u : ℕ) : 𝓞 X.F) ∈ (P.under (𝓞 X.F)).asIdeal := by
      change _ ∈ Ideal.comap _ _
      rw [Ideal.mem_comap, map_natCast]
      exact hTP
    have h7 : ((Pr.T u : ℕ) : 𝓞 X.F ⧸ (P.under (𝓞 X.F)).asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact h6
    have := (P.under (𝓞 X.F)).isPrime
    exact CharP.ringChar_of_prime_eq_zero (hPr.T_prime u) h7
  have hmu := mu.2
  simp only [tupGrp, Subgroup.mem_inf, Subgroup.mem_iInf, mem_kills] at hmu
  have e2 := GlobalTheory.UnifConj.unifVal_conj X.F X.E X.K (mu : Chr X.F X.E X.K) _ P (conjPrime₂ P) hmu.1.1.2
    (hmu.2 _ fun hgood => hgood.2.2 (hplc ▸ hT)) hne.symm hv
  unfold mUof
  rw [dif_pos hi, dif_pos hi, e1, e2, mul_inv]
