-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerNI.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:44.21481+00:00
-- url     : https://prove2.me/submissions/5192af56-5a7c-4363-8744-19e83b6356ec

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubSubSmulEqZeroOfSmulEqZero
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
import Theorems.hex_9b.hex_80.Thm_GlobalTheory_CompanionTheory_TowerNI_ni_of_basis
import Theorems.hex_8f.hex_26.Thm_GlobalTheory_CompanionTheory_TowerNI_hom_sub_mem
import Theorems.hex_c6.hex_d5.Thm_GlobalTheory_CompanionTheory_TowerNI_eig_prod
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_CompanionTheory_TowerNI_tw_facts
import Theorems.hex_f5.hex_02.Thm_CrystallineSemistableComparison_B_Eps_qU_val
import Theorems.hex_ad.hex_28.Thm_GlobalTheory_CompanionTheory_LiftFlat_lift_flat
import Theorems.hex_ca.hex_14.Thm_GlobalTheory_CompanionTheory_PDMap_extended_dividedPowers
import Theorems.hex_01.hex_f4.Thm_GlobalTheory_CompanionTheory_RootAdjoin_nonempty_rootExt
import Theorems.hex_67.hex_07.Thm_GlobalTheory_CompanionTheory_ThickHom_isNilpotent_of_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_36.hex_fa.Thm_GlobalTheory_T_period_ring_base_change_from_universal
import Theorems.hex_1f.hex_c1.Thm_GlobalTheory_T_root_extension_lift
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerNI
namespace GlobalTheory.CompanionTheory.TowerNI
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {F : Fn O} {κ : O →+* OC l} {d : ℕ} {s : F.Small d} (𝒯 : Tower κ s) (k : Bool) (n : ℕ) (𝓛 : Lift s.a (fun k => (s.T k : s.R)) (bs l k n).R (bs l k n).I (κb κ k n)) (δ : DividedPowers ((bs l k n).I.map 𝓛.i)) (hδ : IsDPMorphism (bs l k n).γ δ 𝓛.i) (hp : (bs l k n).p ≠ 0) (hn : IsNilpotent ((bs l k n).p : (bs l k n).R)) (ε : Eps l) (ρ : ℕ → ℕ) (hρ : Slow ρ) (γ : Gam d →* End (liftObj s (b := bs l k n) rfl 𝓛 δ hδ hp hn)) (γ' : Gam d →* End 𝒯.obj) (θ : SingleObj.functor γ ⟶ SingleObj.functor γ' ⋙ gE F κ k n), n ≠ 0 → (∀ j, (θ.app (SingleObj.star _)).φ (𝓛.t j) = 𝒯.A.toAcr n (WittVector.teichmuller l (𝒯.c j 0 : 𝒯.A.A))) → (∀ a j, Thick.Hom.φ (γ a : liftObj s (b := bs l k n) rfl 𝓛 δ hδ hp hn ⟶ liftObj s (b := bs l k n) rfl 𝓛 δ hδ hp hn) (𝓛.t j) = 𝓛.i (ε.qU n) ^ (Multiplicative.toAdd a j) * 𝓛.t j) → (∀ a j, PAlg.Hom.f (A := 𝒯.A) (B := 𝒯.A) (γ' a : 𝒯.obj ⟶ 𝒯.obj).1 (𝒯.c j 0).val = 𝒯.A.s (ε.e 0) ^ (Multiplicative.toAdd a j) * (𝒯.c j 0).val) → Nonempty (NI (Polynomial.X : Polynomial ℤ) (Functor.whiskerRight θ (flt F κ ε k n ρ hρ).rees)) := by
  intro l _ O _ F κ d s 𝒯 k n 𝓛 δ hδ hp hn ε ρ hρ γ γ' θ hn0 h1 h2 h3
  classical
  obtain ⟨X⟩ := GlobalTheory.CompanionTheory.RootAdjoin.nonempty_rootExt l Fact.out 𝓛.D 𝓛.t
  obtain ⟨e₀, hbij, hal, hr⟩ := GlobalTheory.T.root_extension_lift 𝒯 k n 𝓛 δ hδ hp hn X (θ.app (SingleObj.star _)) hn0 h1
  obtain ⟨-, -, -, -, hfil, -, -⟩ := GlobalTheory.T.period_ring_base_change_from_universal 𝒯.A n
  choose mm cc hb hnd using X.mono
  let χ : Gam d → X.ι → Acris l := fun g a =>
    if h : a = X.a₀ then 1 else ∏ j, ε.qk (mm a h) ^ (Multiplicative.toAdd g j * cc a h j)
  have hχ : ∀ g a (h : a ≠ X.a₀), χ g a = ∏ j, ε.qk (mm a h) ^ (Multiplicative.toAdd g j * cc a h j) :=
    fun g a h => dif_neg h
  have hflat := (GlobalTheory.CompanionTheory.LiftFlat.lift_flat 𝓛.i 𝓛.t 𝓛.et).1
  letI alg : Algebra ((SingleObj.functor γ).obj (SingleObj.star _)).B X.E := X.alg
  have hA := @ni_of_basis (bs l k n) (Lc F κ k n) (Acris l) _ ((base l).cris n) ρ hρ ε.μ (ε.μ_mem k (base l) n) d _ _ θ X.ι X.E _ alg X.b X.a₀ X.b_a₀ e₀ hbij hal χ (fun g => dif_pos rfl)
  refine hA ?_ (fun r => fil (DD k (base l) n) r) ?_ ?_ hflat ?_ ?_
  · intro g a
    show (mapAcr (γ' g : 𝒯.obj ⟶ 𝒯.obj).1 n) (e₀ (X.b a)) =
      (mapAcr 𝒯.A.fromBase n) ((base l).cris n (χ g a)) * e₀ (X.b a)
    by_cases ha : a = X.a₀
    · have h0 : χ g a = 1 := dif_pos ha
      have hb1 : e₀ (X.b a) = 1 := by rw [ha, X.b_a₀, map_one]
      rw [hb1, h0, map_one, map_one, map_one, mul_one]
    · have hbe : e₀ (X.b a) = ∏ j, 𝒯.A.toAcr n (WittVector.teichmuller l (𝒯.c j (mm a ha) : 𝒯.A.A)) ^ cc a ha j := by
        rw [hb a ha, map_prod]
        exact Finset.prod_congr rfl fun j _ => by rw [map_pow, hr]
      have hc : ∀ j m, (𝒯.c j (m + 1) : 𝒯.A.A) ^ l = 𝒯.c j m := fun j m => by
        rw [← Units.val_pow_eq_pow_val, 𝒯.c_succ]
      have he := eig_prod 𝒯.A ε n (γ' g : 𝒯.obj ⟶ 𝒯.obj).1 (fun j m => (𝒯.c j m : 𝒯.A.A)) hc
        (Multiplicative.toAdd g) (fun j => h3 g j) (mm a ha) (cc a ha)
      rw [hbe]
      refine he.trans ?_
      rw [← hχ g a ha]
      refine congrArg (· * _) ?_
      exact (mapAcr_cris 𝒯.A.fromBase n _).symm
  · intro r
    exact (GlobalTheory.CompanionTheory.PDMap.extended_dividedPowers (bs l k n).γ 𝓛.i δ hδ).1 r
  · intro r
    exact hfil k r
  · intro k' z
    have hq : 𝓛.i (ε.qU n) - 1 = 𝓛.i ((base l).cris n ε.μ) := by
      rw [Eps.μ, map_sub, map_sub, map_one, map_one, ← Eps.qU_val]
    let φ : 𝓛.D →+* 𝓛.D :=
      Thick.Hom.φ (γ (gen k') : liftObj s (b := bs l k n) rfl 𝓛 δ hδ hp hn ⟶ liftObj s (b := bs l k n) rfl 𝓛 δ hδ hp hn)
    refine (GlobalTheory.CompanionTheory.LiftFlat.lift_flat 𝓛.i 𝓛.t 𝓛.et).2 ((bs l k n).I.map 𝓛.i) (𝓛.i ((base l).cris n ε.μ)) φ
      ?_ (RingHom.ext (Thick.Hom.comm _)) ?_ ?_ z
    · intro x hx
      refine GlobalTheory.CompanionTheory.ThickHom.isNilpotent_of_mem δ hp ?_ hx
      simpa using hn.map 𝓛.i
    · intro j
      have he : φ (𝓛.t j) = 𝓛.i (ε.qU n) ^ (Multiplicative.toAdd (gen k') j) * 𝓛.t j := h2 (gen k') j
      rw [he]
      have hd : 𝓛.i (ε.qU n) - 1 ∣ 𝓛.i (ε.qU n) ^ (Multiplicative.toAdd (gen k') j) - 1 := by
        simpa using sub_dvd_pow_sub_pow (𝓛.i (ε.qU n)) 1 (Multiplicative.toAdd (gen k') j)
      rw [hq] at hd
      refine Ideal.mem_span_singleton.2 ?_
      have : 𝓛.i (ε.qU n) ^ (Multiplicative.toAdd (gen k') j) * 𝓛.t j - 𝓛.t j =
          (𝓛.i (ε.qU n) ^ (Multiplicative.toAdd (gen k') j) - 1) * 𝓛.t j := by ring
      rw [this]
      exact hd.mul_right _
    · exact fun z => hom_sub_mem s rfl 𝓛 δ hδ hp hn (γ (gen k')) z
  · intro a ha
    obtain ⟨k', hk'⟩ := hnd a ha
    obtain ⟨w, ξ, h1', h2', h3'⟩ := tw_facts ε k n hn ρ hρ (mm a ha) (cc a ha k') hk'
    have hg : χ (gen k') a = ε.qk (mm a ha) ^ cc a ha k' := by
      rw [hχ _ _ ha, Finset.prod_eq_single k']
      · simp [gen]
      · intro j _ hj
        simp [gen, Pi.single_eq_of_ne hj]
      · simp
    exact ⟨k', w, ξ, by rw [hg]; exact h1', h2', h3'⟩
end GlobalTheory.CompanionTheory.TowerNI
