-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.cpt_base_change_dominates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:22:06.509832+00:00
-- url     : https://prove2.me/submissions/4af252df-1b60-4517-b8cc-e3fdc017c03c

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorComplexStatement
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompareStatement
import Definitions.hex_f9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeBasisPullbackDominantStatement
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Theorems.hex_94.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_tensor_ker
import Theorems.hex_c6.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_tensor_frac
import Theorems.hex_ea.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_local_transfer
import Theorems.hex_ba.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_local_descend
import Theorems.hex_ca.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_reg_transfer
import Theorems.hex_e9.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_spMap_comp
import Theorems.hex_f5.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_chart_data
import Theorems.hex_1d.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_frac_id
import Theorems.hex_e8.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_mem_regAt_of_eq
import Theorems.hex_5f.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_exists_stalk_of_reg
import Theorems.hex_9a.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_genMap_self
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_95.hex_70.Thm_GlobalTheory_T_alg_closed_tensor_isDomain
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open TensorProduct
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
theorem _root_.solution (K C : Type) [Field K] [CharZero K] [Field C] [Algebra K C] (s : X ⟶ Sp K)
    [Algebra K Ω] (ξ : Sp Ω ⟶ X) (hξs : ξ ≫ s = spMap (algebraMap K Ω)) (hξ : IsCptGen ξ)
    (hCC : ConstClosed K Ω) :
    ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra C Ω') (i : Ω →+* Ω')
      (ξ' : Sp Ω' ⟶ pullback s (spMap (algebraMap K C))),
      ξ' ≫ pullback.snd s (spMap (algebraMap K C)) = spMap (algebraMap C Ω') ∧
      Dominates ξ' ξ (pullback.fst s (spMap (algebraMap K C))) i ∧ IsCptGen ξ' ∧
      ∀ p' : ↥(pullback s (spMap (algebraMap K C))),
        genPt ξ ⤳ pullback.fst s (spMap (algebraMap K C)) p' → genPt ξ' ⤳ p' := by
  haveI hdom : IsDomain (Ω ⊗[K] C) := GlobalTheory.T.alg_closed_tensor_isDomain K Ω C fun a ha => by
    obtain ⟨x, y, hy, h⟩ := hCC a ha
    exact ⟨x / y, by rw [map_div₀, ← h, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hy)]⟩
  let aT := algebraMap (Ω ⊗[K] C) (FractionRing (Ω ⊗[K] C))
  let i : Ω →+* FractionRing (Ω ⊗[K] C) :=
    aT.comp (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := Ω) (B := C))
  let ic : C →+* FractionRing (Ω ⊗[K] C) :=
    aT.comp (Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := C)).toRingHom
  letI alg' : Algebra C (FractionRing (Ω ⊗[K] C)) := ic.toAlgebra
  have hcond : (spMap i ≫ ξ) ≫ s = spMap ic ≫ spMap (algebraMap K C) := by
    rw [Category.assoc, hξs, spMap_comp, spMap_comp]
    have e : i.comp (algebraMap K Ω) = ic.comp (algebraMap K C) := by
      ext k
      have e0 : algebraMap K Ω k ⊗ₜ[K] (1 : C) = (1 : Ω) ⊗ₜ[K] algebraMap K C k := by
        simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      show aT (algebraMap K Ω k ⊗ₜ[K] (1 : C)) = aT ((1 : Ω) ⊗ₜ[K] algebraMap K C k)
      rw [e0]
    rw [e]
  let ξ' : Sp (FractionRing (Ω ⊗[K] C)) ⟶ pullback s (spMap (algebraMap K C)) := pullback.lift _ _ hcond
  have h1 : ξ' ≫ pullback.fst s (spMap (algebraMap K C)) = spMap i ≫ ξ := pullback.lift_fst _ _ _
  have h2 : ξ' ≫ pullback.snd s (spMap (algebraMap K C)) = spMap ic := pullback.lift_snd _ _ _
  have hD : Dominates ξ' ξ (pullback.fst s (spMap (algebraMap K C))) i := h1
  have H1 : ∀ (p' : ↥(pullback s (spMap (algebraMap K C)))),
      genPt ξ ⤳ pullback.fst s (spMap (algebraMap K C)) p' →
      genPt ξ' ⤳ p' ∧ ∀ h : genPt ξ' ⤳ p', Function.Injective (genMap ξ' ⟨p', h⟩) := by
    intro p' hp
    obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset
      (show pullback.fst s (spMap (algebraMap K C)) p' ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨A, _, _, a, j, φ, ha, hr, hφ, hj, hjf, hjr, hjξ⟩ :=
      chart_data s ξ hξs ξ' h1 h2 U hU (hp.mem_open U.2 hpU)
    have hpr : p' ∈ Set.range j := by rw [hjr]; exact hpU
    obtain ⟨P, rfl⟩ := hpr
    have hQ : a (spMap (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := A) (B := C)) P) =
        pullback.fst s (spMap (algebraMap K C)) (j P) := by
      have := congrArg (fun g => g P) hjf
      simpa only [Scheme.Hom.comp_apply] using this.symm
    have h₁ : genPt ξ ⤳ a (spMap (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := A) (B := C)) P) := by
      rw [hQ]; exact hp
    have H := local_descend ξ a φ.toRingHom hφ _ h₁ (hξ.inj ⟨_, h₁⟩)
    refine local_transfer ξ' j _ hjξ P fun b hb => ?_
    have hb' : Algebra.TensorProduct.map φ (AlgHom.id K C) b = 0 :=
      IsFractionRing.injective (Ω ⊗[K] C) (FractionRing (Ω ⊗[K] C)) (by simpa using hb)
    haveI hprime : (spMap (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := A) (B := C)) P).asIdeal.IsPrime :=
      PrimeSpectrum.isPrime _
    obtain ⟨d, hd, h⟩ := tensor_ker φ
      (spMap (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := A) (B := C)) P).asIdeal.primeCompl
      (fun a ha => by
        obtain ⟨u, hu, h⟩ := H a ha
        exact ⟨u, hu, h⟩) b hb'
    exact ⟨d ⊗ₜ[K] (1 : C), hd, h⟩
  refine ⟨FractionRing (Ω ⊗[K] C), inferInstance, alg', i, ξ', h2, hD, ⟨⟨?_, ?_⟩, fun p => ?_⟩,
    fun p' hp => (H1 p' hp).1⟩
  · have h0 := (H1 (genPt ξ') (hD.specializes (CptModel.self ξ'))).2 (specializes_refl _)
    have h3 : genMap ξ' ⟨genPt ξ', specializes_refl _⟩ = (Scheme.stalkClosedPointTo ξ').hom :=
      CptModel.genMap_self ξ'
    rw [h3] at h0
    exact h0
  · intro c
    obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset (show genPt ξ ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨A, _, _, a, j, φ, ha, hr, hφ, hj, hjf, hjr, hjξ⟩ := chart_data s ξ hξs ξ' h1 h2 U hU hpU
    have hQ₀ : a (genPt (spMap φ.toRingHom)) = genPt ξ := congrArg genPt hφ
    have hreg1 : genPt ξ ⤳ a (genPt (spMap φ.toRingHom)) := by rw [hQ₀]
    have H : ∀ w : Ω, ∃ a' d, φ d ≠ 0 ∧ w * φ d = φ a' := fun w => by
      obtain ⟨a', d, -, h0, he⟩ :=
        (reg_transfer ξ a φ.toRingHom hφ _ hreg1 w).1 (mem_regAt_of_eq hξ ⟨_, hreg1⟩ hQ₀ w)
      exact ⟨a', d, h0, he⟩
    generalize he : (algebraMap (Ω ⊗[K] C) (FractionRing (Ω ⊗[K] C))).comp
      (Algebra.TensorProduct.map φ (AlgHom.id K C)).toRingHom = e at hjξ
    have hP₀ : j (genPt (spMap e)) = genPt ξ' := congrArg genPt hjξ
    have hreg2 : genPt ξ' ⤳ j (genPt (spMap e)) := by rw [hP₀]
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := Ω ⊗[K] C) c
    obtain ⟨d₁, b₁, m₁, e₁⟩ := tensor_frac φ H x
    obtain ⟨d₂, b₂, m₂, e₂⟩ := tensor_frac φ H y
    have hy0 : aT y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    have eD : ∀ d, e (d ⊗ₜ[K] (1 : C)) = i (φ d) := fun d => by
      subst he
      show aT (Algebra.TensorProduct.map φ (AlgHom.id K C) (d ⊗ₜ[K] (1 : C))) = aT (φ d ⊗ₜ[K] (1 : C))
      simp
    have eb : ∀ (d : A) (b : A ⊗[K] C) (z : Ω ⊗[K] C),
        φ d ⊗ₜ[K] (1 : C) * z = Algebra.TensorProduct.map φ (AlgHom.id K C) b → e b = i (φ d) * aT z := by
      intro d b z hz
      subst he
      show aT (Algebra.TensorProduct.map φ (AlgHom.id K C) b) = aT (φ d ⊗ₜ[K] (1 : C)) * aT z
      rw [← hz, map_mul]
    have i1 : i (φ d₁) ≠ 0 := (map_ne_zero i).2 m₁
    have i2 : i (φ d₂) ≠ 0 := (map_ne_zero i).2 m₂
    have hne : e ((d₁ ⊗ₜ[K] (1 : C)) * b₂) ≠ 0 := by
      rw [map_mul, eD, eb d₂ b₂ y e₂]
      exact mul_ne_zero i1 (mul_ne_zero i2 hy0)
    refine exists_stalk_of_reg ⟨_, hreg2⟩ hP₀ ((reg_transfer ξ' j e hjξ _ hreg2 _).2
      ⟨(d₂ ⊗ₜ[K] (1 : C)) * b₁, (d₁ ⊗ₜ[K] (1 : C)) * b₂, ?_, hne, ?_⟩)
    · intro hu
      change _ ∈ (genPt (CptModel.pt e)).asIdeal at hu
      rw [CptModel.genPt_asIdeal] at hu
      exact hne hu
    · rw [map_mul, map_mul, eD, eD, eb d₁ b₁ x e₁, eb d₂ b₂ y e₂]
      exact frac_id _ _ _ _ hy0
  · exact (H1 p.1 (hD.specializes p)).2 p.2
end GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
