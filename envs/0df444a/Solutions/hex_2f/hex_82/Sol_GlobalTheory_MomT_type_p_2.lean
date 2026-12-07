-- Prove2me | solution 2 for GlobalTheory.MomT.type_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:32.402197+00:00
-- url     : https://prove2.me/submissions/bbbe003b-a689-49ed-8b57-f25d4f0b1362

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ce.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFacts
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotDivLatMulLatHomAt
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepsSupOfFiniteQuot
import Definitions.hex_f3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFacts
import Definitions.hex_33.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSplitPlace
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Definitions.hex_74.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegOneZpowRound
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentCompanion
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexPerDvd
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ApplyMemLocP
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Definitions.hex_b6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemSuppBarOfNe
import Theorems.hex_a8.hex_49.Thm_GlobalTheory_MomT_conjO_conjO
import Theorems.hex_c5.hex_d8.Thm_GlobalTheory_MomT_Ctx_ne_zero
import Theorems.hex_7c.hex_b1.Thm_GlobalTheory_MomT_Ctx_sub
import Theorems.hex_e4.hex_6a.Thm_GlobalTheory_MomT_assemble_phi
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_bc.hex_29.Thm_GlobalTheory_AdjMem_adj_per_mem
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_38.hex_0c.Thm_GlobalTheory_MomT_CosetSum_lat
import Theorems.hex_a7.hex_62.Thm_GlobalTheory_MomT_CosetSum_moments_coset_sum
import Theorems.hex_6d.hex_ff.Thm_GlobalTheory_MomT_HalfIncl_half_inclusions
import Theorems.hex_7f.hex_d5.Thm_GlobalTheory_MomT_IdxBound_relIndex_per_dvd
import Theorems.hex_ef.hex_72.Thm_GlobalTheory_MomT_LatFin_per_lattice_facts
import Theorems.hex_5e.hex_e4.Thm_GlobalTheory_MomT_clo_congr
import Theorems.hex_1f.hex_bb.Thm_GlobalTheory_MomT_finite_quot_divLat_mulLat_homAt
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_MomT_mem_smulLat
import Theorems.hex_1c.hex_f4.Thm_GlobalTheory_RepsMod_reps_facts
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.MomT
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable
variable {X : Fields} {A : Amb X} {a b : ℕ} {S SG SG₁ SG₂ : Finset (HeightOneSpectrum (𝓞 X.E))} {ϖ : 𝓞 X.E} {p g cA : ℕ}
  [Fact p.Prime] {lam : TaylorLogMetric.Qbar →+* ℂ_[p]} {ι : X.K →+* ℂ_[p]} {un : X.Tau → ℂ_[p]} {w : HeightOneSpectrum (𝓞 X.K)}
namespace GlobalTheory.MomT
theorem _root_.solution (h : Ctx A a b S SG ϖ p g cA) (hlam : ∀ k, A.σ₀ k ∈ TaylorLogMetric.Qbar ∧ TaylorLogMetric.lamC lam (A.σ₀ k) = ι k)
    (hw : Induces ι w) (d : DecoSet X.E a (divs ϖ) SG₁) (d' : DecoSet X.E b (divs ϖ) SG₂) (hstd : StdAtT d.1)
    (hχ : A.chiF a b d.1.N d'.1.N ∈ TaylorLogMetric.Qbar) (hχ1 : ‖TaylorLogMetric.lamC lam (A.chiF a b d.1.N d'.1.N)‖ = 1)
    (Ξ₀ : HomE X.E a b → X.K) (hΞ : OffDatum cA (p * g) d.1.N d'.1.N SG w Ξ₀)
    (hm : PtMom A a b lam ι un (star (ϖ : X.E) / (ϖ : X.E))) (hnorm : ∀ P ∈ divs ϖ, Ideal.absNorm P.asIdeal = p)
    (N'' : Submodule (𝓞 X.E) (Sp X.E b)) (hN'' : IsSdLat N'')
    (hc : (∀ y ∈ d'.1.N, (ϖ : X.E) • y ∈ N'') ∧ (∀ y ∈ N'', star (ϖ : X.E) • y ∈ d'.1.N) ∧
      ∀ (P : ↥(divs ϖ)) (y : Sp X.E b), y ∈ localization₂ P.1.asIdeal N'' ↔ y ∈ d'.1.at P.1 ∧ d'.1.f P y = 0)
    (κ : ℂ) (hκ : κ ∈ TaylorLogMetric.Qbar) (hκ1 : ‖TaylorLogMetric.lamC lam κ‖ ^ 2 ≤ (p : ℝ) ^ ((divs ϖ).card * a))
    (hmove : ∀ R : Finset (HomE X.E a b), IsReps (per A d.1.N d'.1.N).toAddSubgroup (per A d.1.N N'').toAddSubgroup R →
      ∀ z, ∑ y ∈ R, Wx A y (A.e a b d.1.N d'.1.N) z = ((Real.sqrt (R.card : ℝ) : ℝ) : ℂ) * κ * A.e a b d.1.N N'' z) :
    InIntClosure (suppP d.1 d'.1) (fun x m => ((p : ℂ_[p]) ^ ((divs ϖ).card * a))⁻¹ * ptTab ι un x m)
      (RatIdx A S cA (p * g) d.1.N d'.1.N fun x => phiT X.K d.1 d'.1 x * Ξ₀ x)
      fun m => ι (jetSum A S cA (p * g) d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Ξ₀ x) m) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.sub
  have hN : IsSdLat d.1.N := ⟨d.2.lat, d.2.uni⟩
  have hN' : IsSdLat d'.1.N := ⟨d'.2.lat, d'.2.uni⟩
  obtain ⟨hAA, -, -, -, l4, -⟩ := _root_.GlobalTheory.MomT.HalfIncl.half_inclusions X A a b S SG ϖ p g cA d.1.N d'.1.N h hN hN'
  have hFG : A.AA.FG := h.2.1.2.2.2.2.1
  have hU : A.AAUnit S := h.2.1.2.2.2.1
  set r : X.E := ((cA * g : ℕ) : X.E) * star (ϖ : X.E) with hr
  have hrO : ∀ (W : Type) [AddCommGroup W] [Module X.E W] [Module (𝓞 X.E) W] [IsScalarTower (𝓞 X.E) X.E W] (y : W),
      r • y = (((cA * g : ℕ) : 𝓞 X.E) * X.conjO ϖ) • y := by
    intro W _ _ _ _ y
    rw [← algebraMap_smul X.E (((cA * g : ℕ) : 𝓞 X.E) * X.conjO ϖ) y, map_mul, map_natCast]
    rfl
  have hC : ∀ y ∈ (smulLat r (per A d.1.N d'.1.N ⊓ per A d.1.N N'')).toAddSubgroup,
      y ∈ homAt S d.1.N d'.1.N ∧ y ∈ mulLat (p * g) (homAt SG d.1.N d'.1.N) ∧
      ∀ P : ↥(divs ϖ), ∀ v ∈ d.1.at P.1, y v ∈ d'.1.at P.1 ∧ d'.1.f P (y v) = 0 := by
    intro y hy
    obtain ⟨m, hm', rfl⟩ := (mem_smulLat _ _ _).1 hy
    refine ⟨?_, (l4 m hm'.1).2.2.1, fun P v hv => (hc.2.2 P _).1 ?_⟩
    · rw [hrO]; exact Submodule.smul_mem _ _ (l4 m hm'.1).1
    · rw [LinearMap.smul_apply, hrO]
      exact Submodule.smul_mem _ _
        (((_root_.GlobalTheory.MomT.LatFin.per_lattice_facts X A a b d.1.N N'' hFG hAA hN hN'').2.2.2 P.1 (hU P.1 (s1 P.2)) m).1 (le_locP _ _ hm'.2) v hv)
  obtain ⟨J, hJ⟩ := (_root_.GlobalTheory.RepsMod.reps_facts (HomE X.E a b)).1 (mulLat (p * g) (homAt S d.1.N d'.1.N)).toAddSubgroup
    (smulLat r (per A d.1.N d'.1.N ⊓ per A d.1.N N'')).toAddSubgroup (by
      have hf := _root_.GlobalTheory.MomT.finite_quot_divLat_mulLat_homAt X.E a b S d.1.N d'.1.N cA (p * g) hN.1 hN'.1 s4 s5
      have h1 : (mulLat (p * g) (homAt S d.1.N d'.1.N)).toAddSubgroup.relIndex
          (divLat cA (homAt S d.1.N d'.1.N)).toAddSubgroup ≠ 0 := @AddSubgroup.index_ne_zero_of_finite _ _ _ hf
      intro h0
      exact h1 (AddSubgroup.relIndex_eq_zero_of_le_right
        (fun y hy => Submodule.smul_mem (homAt S d.1.N d'.1.N) (cA : 𝓞 X.E) (hC y hy).1) h0))
  refine assemble_phi h hlam hw d d' hχ hχ1 Ξ₀ hΞ _ hC J hJ _ _ fun x hx hs => ?_
  refine clo_congr (_root_.GlobalTheory.MomT.CosetSum.moments_coset_sum X A a b S SG ϖ p g cA d.1.N d'.1.N N'' lam ι un κ _ h hN hN' hN'' hc.1 hc.2.1 hm hκ hκ1
    (_root_.GlobalTheory.MomT.IdxBound.relIndex_per_dvd X A a b SG₂ ϖ p d.1.N d' N'' hFG hAA (fun P hP => hU P (s1 hP)) h.ne_zero hnorm hN hN''
      (fun P hP => hstd ⟨P, hP⟩) hc) hmove J hJ x hx fun P hP v hv => (hs ⟨P, hP⟩ v hv).1)
    (fun t ht P y hy hf => ?_) subset_rfl fun _ _ => rfl
  refine _root_.GlobalTheory.AdjMem.adj_per_mem X A a b d.1.N N'' P.1 hN hN'' (h.2.2.1 _ ?_) t ht y ((hc.2.2 P y).2 ⟨hy, hf⟩)
  have h0 : X.conjO ϖ ≠ 0 := by
    intro h0
    have := h.2.2.2.2.2.1
    rw [h0, mul_zero] at this
    exact h.2.2.2.2.1.ne_zero (by exact_mod_cast this.symm)
  rw [mem_divs h0, mem_conjP]
  have : cO X.E (X.conjO ϖ) = ϖ := conjO_conjO ϖ
  rw [this]
  exact (mem_divs h.ne_zero _).1 P.2
end GlobalTheory.MomT
