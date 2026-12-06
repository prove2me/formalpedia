-- Prove2me | solution 1 for GlobalTheory.StdInfChar.genInfChar_of_isFactor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:14:22.933843+00:00
-- url     : https://prove2.me/submissions/056b7ce5-a2c8-4580-9372-4ba469ed5181

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_d5.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorPowUpperVanishHolds
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothCycOfKFinSmooth
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectorsStatement
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterFactor
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_39.hex_06.Thm_Formalism_REAL_generatorTraceCentral_holds
import Theorems.hex_7b.hex_dc.Thm_GlobalTheory_GKModule_isKStableOn_kFinVec
import Theorems.hex_35.hex_0f.Thm_GlobalTheory_Published_Langlands_exists_isHaarSub_nbar
import Theorems.hex_3f.hex_24.Thm_GlobalTheory_SmoothCyclicApprox_smoothVec_of_smoothOnH
import Theorems.hex_26.hex_50.Thm_GlobalTheory_StdInfChar_exists_isKFin_ne_zero
import Theorems.hex_e2.hex_e1.Thm_GlobalTheory_StdInfChar_exists_ker_sup_range
import Theorems.hex_97.hex_e9.Thm_GlobalTheory_StdInfChar_exists_lieSet_add
import Theorems.hex_c8.hex_21.Thm_GlobalTheory_StdInfChar_isGKHom_pow
import Theorems.hex_0c.hex_ff.Thm_GlobalTheory_StdInfChar_isGKSub_ker_range
import Theorems.hex_ea.hex_19.Thm_GlobalTheory_StdInfChar_map_etr
import Theorems.hex_90.hex_04.Thm_GlobalTheory_StdInfChar_ringHom_etr
import Theorems.hex_0a.hex_73.Thm_GlobalTheory_T_gl_relations_on_k_finite_vectors
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.StdInfChar
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem solution : GlobalTheory.Published.LanglandsClassification → ∀ (n : ℕ) (ε : Fin n → Bool) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsIrrAdm ε π → (∀ v, IsKFin ε π v → Formalism.QuantumDeterminants.SmoothOnH (Jm ε) (fun g => π g v)) → ∀ χ : Fin n → ℂ, HasInfChar ε χ π → ∀ I : IndModule ε, I.Positive → ∀ Z, IsFactor ε I.ρ Z (kFinVec ε I.ρ) π → (∀ (k : ℕ) v, IsKFin ε I.ρ v → ∃ N : ℕ, actU ε I.ρ ((etr (Egl n) (k + 1) - algebraMap ℂ _ (gelfVal χ (k + 1))) ^ N) v = 0) := by
  intro hL n ε V _ _ _ π hπ hsm χ hχ I hI Z hF k v hv
  obtain ⟨hadm, ⟨l, hl⟩, hGK, -⟩ := hL.1 n ε I
  obtain ⟨ν, hν⟩ := GlobalTheory.Published.Langlands.exists_isHaarSub_nbar I.toDatum
  obtain ⟨-, -, Z₀, -, hZg, hZ₀, hmax, -⟩ := hL.2.1 n ε I hI ν hν
  obtain ⟨-, -, -, T, hT, -, -, hTL⟩ := hF
  have hTm : ∀ w ∈ kFinVec ε I.ρ, T w ∈ kFinVec ε π := fun w hw => hT ▸ Submodule.mem_map_of_mem hw
  have hGK' : IsGKSub ε π (kFinVec ε π) := by
    refine ⟨fun w hw => GlobalTheory.SmoothCyclicApprox.smoothVec_of_smoothOnH
      (IsUnit.of_mul_eq_one _ (Jm_mul_self ε)) (hsm w hw), fun w hw => hw, isKStableOn_kFinVec ε π,
      fun X hX w hw => ?_⟩
    rw [← hT] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [← hTL X hX u hu]
    exact hTm _ (hGK.lieStable X hX u hu)
  obtain ⟨A, hA, hP, hact, hK, -⟩ := GlobalTheory.T.gl_relations_on_k_finite_vectors n ε I.H I.ρ hadm hGK
  obtain ⟨A', hA', -, -, -, hχ'⟩ := GlobalTheory.T.gl_relations_on_k_finite_vectors n ε V π hπ.2.1 hGK'
  set E : Fin n → Fin n → Module.End ℂ (kFinVec ε I.ρ) := fun a b => A (Matrix.single a b 1) with hE
  have hgl : GlRel E := by simpa using (hP 1 isUnit_one).1
  set c := gelfVal χ (k + 1)
  set φ : Module.End ℂ (kFinVec ε I.ρ) := etr E (k + 1) - algebraMap ℂ _ c with hφ
  have hφv : ∀ u, φ u = etr E (k + 1) u - c • u := fun u => by simp [hφ]

  have hcomm : ∀ X u, etr E (k + 1) (A X u) = A X (etr E (k + 1) u) := fun X u => by
    have h1 : A X = ∑ a, ∑ b, X a b • E a b := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      simp only [map_sum, hE, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    have h2 := fun a b u => LinearMap.congr_fun (generatorTraceCentral_holds _ n E hgl (k + 1) a b) u
    simp only [Module.End.mul_apply] at h2
    simp only [h1, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h2]
  have hhom : IsGKHom ε I.ρ I.ρ φ := by
    refine ⟨fun κ hκ u w e => ?_, fun X hX u w e => ?_⟩
    · simp only [hφv, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, hK κ hκ (k + 1) u w e, e]
    · obtain rfl : w = A X u := Subtype.ext (e.trans (hA X hX u).symm)
      rw [← hA X hX, hφv, hφv, hcomm, map_sub, map_smul]

  let T' : kFinVec ε I.ρ →ₗ[ℂ] kFinVec ε π := T.restrict hTm
  have hTA : ∀ Y u, T' (A Y u) = A' Y (T' u) := fun Y u => by
    have h1 : ∀ X ∈ lieSet ε, T' (A X u) = A' X (T' u) := fun X hX => Subtype.ext (by
      rw [hA' X hX]
      change T (A X u) = dRep π X (T u)
      rw [hA X hX, hTL X hX _ u.2])
    obtain ⟨X₁, h₁, X₂, h₂, rfl⟩ := exists_lieSet_add ε Y
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1 _ h₁, h1 _ h₂]
  have hTφ : ∀ u, T' (φ u) = 0 := fun u => by
    rw [hφv, map_sub, map_smul, map_etr T' (fun a b u => hTA _ u), hχ' χ hχ, sub_self]
  obtain ⟨N, hN⟩ := exists_ker_sup_range φ (fun Y => IsGKSub ε I.ρ (Y.map (kFinVec ε I.ρ).subtype))
    (fun i => (isGKSub_ker_range hGK (isGKHom_pow hhom i)).2) l fun r Y hY hm =>
      hl r _ hY ((Submodule.map_strictMono_of_injective (kFinVec ε I.ρ).injective_subtype).comp hm)
  obtain ⟨hker, hran⟩ := isGKSub_ker_range hGK (isGKHom_pow hhom (N + 1))
  have hran' : (LinearMap.range (φ ^ (N + 1))).map (kFinVec ε I.ρ).subtype ≤ Z₀ := by
    refine (hmax _ hran).resolve_left fun e => ?_
    haveI := hπ.1
    obtain ⟨s, hs0, hs⟩ := exists_isKFin_ne_zero hπ.2.1.1 hπ.2.1.2.1
    have : s ∈ (kFinVec ε I.ρ).map T := hT ▸ hs
    obtain ⟨u, hu, rfl⟩ := this
    rw [← e] at hu
    obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hu
    rw [pow_succ'] at hs0
    exact hs0 (congrArg Subtype.val (hTφ _))
  have hker' : (LinearMap.ker (φ ^ (N + 1))).map (kFinVec ε I.ρ).subtype = kFinVec ε I.ρ := by
    refine (hmax _ hker).resolve_right fun e => hZ₀ (le_antisymm (fun w hw => hZg.kFin w hw) ?_)
    have := sup_le e hran'
    rwa [← Submodule.map_sup, hN, Submodule.map_subtype_top] at this
  refine ⟨N + 1, ?_⟩
  have hv' : v ∈ (LinearMap.ker (φ ^ (N + 1))).map (kFinVec ε I.ρ).subtype := hker'.symm ▸ hv
  obtain ⟨u, hu, rfl⟩ := hv'
  rw [Submodule.subtype_apply, hact, map_pow, map_sub, AlgHom.commutes]
  have := ringHom_etr (FreeAlgebra.lift ℂ (fun ab : Fin n × Fin n => A (Matrix.single ab.1 ab.2 1))).toRingHom
    (Egl n) (k + 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Egl, FreeAlgebra.lift_ι_apply] at this
  erw [this]
  exact congrArg Subtype.val (LinearMap.mem_ker.1 hu)
