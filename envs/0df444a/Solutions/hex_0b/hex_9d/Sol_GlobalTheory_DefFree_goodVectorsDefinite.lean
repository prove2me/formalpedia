-- Prove2me | solution 1 for GlobalTheory.DefFree.goodVectorsDefinite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:27:45.048252+00:00
-- url     : https://prove2.me/submissions/9f972731-81ee-4adf-b488-5b428c507519

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPartStatement
import Definitions.hex_25.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointActsLinearlyOnMultiplicityValuesPosDefStatement
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPosStatement
import Definitions.hex_78.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefiniteStatement
import Definitions.hex_3b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValuesStatement
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrimeStatement
import Definitions.hex_1d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOfFinOrderOfConjMemSelfDualLatticeStabilizerStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDefiniteSelfDualOfBaseFramePosDefStatement
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeMonoidAlgebraOfCharacterVanishesOffOneStatement
import Definitions.hex_15.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMulFinrankSubgroupEigenspaceOfTraceVanishesStatement
import Definitions.hex_db.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenericSeriesSquarefreeLabelsStatement
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorCoeffEqProdAtTwoTypePrimesStatement
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGLStatement
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeLevelIdempotentProductAndCentralProductStatement
import Definitions.hex_6a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePrimeLargeAndOneModSixteenQDStatement
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Definitions.hex_c7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodTupleProjectorIsProjCentral
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin
import Definitions.hex_7c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNilpotentSubOneOfFullBlockUnipotent
import Theorems.hex_a2.hex_44.Thm_Formalism_BasicNotions_Scale_ez_le
import Theorems.hex_5d.hex_49.Thm_Formalism_L2_DIV_class_set_finite
import Theorems.hex_4d.hex_7a.Thm_Formalism_L2_DIV_mk_rep
import Theorems.hex_98.hex_d9.Thm_GlobalTheory_BadShare_Basic_countAt_of_trace_eq_zero
import Theorems.hex_62.hex_14.Thm_GlobalTheory_BadShare_Basic_isProj_tens2
import Theorems.hex_eb.hex_a1.Thm_GlobalTheory_BadShare_eGood_isProj_central
import Theorems.hex_d7.hex_45.Thm_GlobalTheory_DefFree_allPlus_last
import Theorems.hex_75.hex_4c.Thm_GlobalTheory_DefFree_central_tens2
import Theorems.hex_c5.hex_1a.Thm_GlobalTheory_DefFree_coe_finU
import Theorems.hex_fb.hex_ca.Thm_GlobalTheory_DefFree_d0_eq
import Theorems.hex_14.hex_eb.Thm_GlobalTheory_DefFree_dGood_eq
import Theorems.hex_e0.hex_53.Thm_GlobalTheory_DefFree_evAt_apply
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_DefFree_exists_mult_value
import Theorems.hex_80.hex_b4.Thm_GlobalTheory_DefFree_finrank_multilinear
import Theorems.hex_59.hex_3e.Thm_GlobalTheory_DefFree_fixed_last
import Theorems.hex_ee.hex_9c.Thm_GlobalTheory_DefFree_gam_last
import Theorems.hex_56.hex_e4.Thm_GlobalTheory_DefFree_levFn_eq_one_chainMember_flags_trivial
import Theorems.hex_d0.hex_4e.Thm_GlobalTheory_DefFree_posDef_last
import Theorems.hex_2f.hex_9c.Thm_GlobalTheory_DefFree_sign_at_base_place_eq_embedding
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_DefFree_unimod_last
import Theorems.hex_ea.hex_72.Thm_GlobalTheory_DefFree_unipAt_of_mem
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_DefLift_AllPlus_finite_smooth_irreducible
import Theorems.hex_6b.hex_aa.Thm_GlobalTheory_GeoActRoad_levelLiftsExist_gridVertexSpaces
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_c5.hex_83.Thm_GlobalTheory_Published_GreenCuspidal_green
import Theorems.hex_79.hex_43.Thm_GlobalTheory_T_card_mul_finrank_subgroupEigenspace_of_trace_vanishes
import Theorems.hex_26.hex_b9.Thm_GlobalTheory_T_coeff_e0_eq_eGood_mul_eGood
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_T_exists_coefficientSpace_dual_discreteSeriesModel_posDef
import Theorems.hex_fd.hex_5c.Thm_GlobalTheory_T_exists_genericSeries_squarefreeLabels
import Theorems.hex_81.hex_d2.Thm_GlobalTheory_T_finrank_eq_card_mul_and_trace_eq_zero_of_free_values_alt
import Theorems.hex_64.hex_f8.Thm_GlobalTheory_T_free_monoidAlgebra_of_character_vanishes_off_one
import Theorems.hex_1f.hex_bc.Thm_GlobalTheory_T_levels_read_on_product_primeFieldGL
import Theorems.hex_b1.hex_7d.Thm_GlobalTheory_T_range_levelIdempotentProduct_and_centralProduct
import Theorems.hex_5a.hex_15.Thm_GlobalTheory_T_realPoint_acts_linearly_on_multiplicity_values_posDef
import Theorems.hex_8b.hex_ca.Thm_GlobalTheory_T_typePrime_large_and_one_mod_sixteen_q_d
import Theorems.hex_eb.hex_2c.Thm_GlobalTheory_T_unitaryGroup_adelicClasses_via_finiteAdelicPart
import Theorems.hex_52.hex_37.Thm_GlobalTheory_sizes_record_at
import Theorems.hex_ee.hex_26.Thm_UpperTheory_Win_badShare_win
import Theorems.hex_5d.hex_01.Thm_UpperTheory_Win_fm_div_min_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_multiplicityMap_prescribed_value_definite : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (c : CoefA V) (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ) (β : GL (Fin V.rank) (EAf D)) (L : LevDat D.host.E ℂ V.rank), IsInfFam θ → V.SigOK → V.IsDefinite → c.Is → IsDualPair θ M c pr → Function.Surjective pr → (∀ x, levFn β (flag1L L) x = 1) → (∀ c₀ : Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L)), Gam c₀ = ⊥) → ∀ (h : GA D V) (ℓ : MultilinearMap ℂ (fun τ : D.what₂.Tau => M.sm τ) ℂ), ∃ T ∈ Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L)), evAt M h T = ℓ ∧ ∀ h' : GA D V, clsA V (lev D.sp.cm V.gram β (flag1L L)) h' ≠ clsA V (lev D.sp.cm V.gram β (flag1L L)) h → evAt M h' T = 0 := by
  first | exact @GlobalTheory.DefFree.exists_mult_value | exact GlobalTheory.DefFree.exists_mult_value | (intros; apply GlobalTheory.DefFree.exists_mult_value <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
namespace GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem principal_count {θ : InfFam D} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) {β : GL (Fin V.rank) (EAf D)}
    {L : LevDat D.host.E ℂ V.rank} (hθ : IsInfFam θ) (hs : V.SigOK) (hd : V.IsDefinite) (hM : AllPlus M)
    (hχ : ∀ x, levFn β (flag1L L) x = 1) [Finite (Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L)))]
    (hΓ : ∀ c : Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L)), Gam c = ⊥) :
    FiniteDimensional ℂ (Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L))) ∧
      Module.finrank ℂ (Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L))) =
        Nat.card (Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L))) * ∏ τ, Module.finrank ℂ (M.H τ) ∧
      ∀ (H : Type) [AddCommGroup H] [Module ℂ H] (e : H →ₗ[ℂ] MMap M), Function.Injective e →
        LinearMap.range e = Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L)) → ∀ (A : Module.End ℂ H) (κ : GA D V),
        (∀ x v h, e (A x) v h = e x v (h * κ)) →
        (∀ h, clsA V (lev D.sp.cm V.gram β (flag1L L)) (h * κ) ≠ clsA V (lev D.sp.cm V.gram β (flag1L L)) h) →
        LinearMap.trace ℂ H A = 0 := by
  have hfin := GlobalTheory.DefLift.AllPlus.finite_smooth_irreducible D V S M hM
  haveI : ∀ τ, FiniteDimensional ℂ (M.H τ) := fun τ => (hfin τ).1
  obtain ⟨c, pr, hc, hpr, hsurj⟩ := GlobalTheory.T.exists_coefficientSpace_dual_discreteSeriesModel_posDef D θ V S M hθ hM
  obtain ⟨a1, -, -, -, a5⟩ := GlobalTheory.T.unitaryGroup_adelicClasses_via_finiteAdelicPart D V
  obtain ⟨h1, h2, h3⟩ := GlobalTheory.T.finrank_eq_card_mul_and_trace_eq_zero_of_free_values_alt (GA D V) _ (MMap M) _ (clsA V (lev D.sp.cm V.gram β (flag1L L))) (evAt M)
    (Mult θ M (levS V β (flag1L L)) (levChi V β (flag1L L)))
    (fun c => by
      obtain ⟨h, -, e⟩ := a1 (rep c)
      exact ⟨h, by rw [clsA, e, mk_rep]⟩)
    (fun T hT => by
      ext v h
      exact congrArg (fun f => f v) (hT h))
    (fun h h' e => by
      obtain ⟨γ, hγ, κ, hκ, k, hk, rfl⟩ := (a5 _ h h').1 e
      obtain ⟨φ, hφ⟩ := GlobalTheory.T.realPoint_acts_linearly_on_multiplicity_values_posDef D θ V S M hθ hM k hk
      refine ⟨φ, fun T hT => ?_⟩
      rw [hφ _ _ T hT]
      congr 1
      ext v
      have hT' := (GlobalTheory.MultMem.mem_mult_iff D θ V S M _ _ T).1 hT
      rw [evAt_apply, evAt_apply, hT'.lev v κ hκ, (hT'.aut v).left γ hγ, levChi, hχ, Units.val_one, one_mul])
    (GlobalTheory.T.exists_multiplicityMap_prescribed_value_definite D θ V S M c pr β L hθ hs hd hc hpr hsurj hχ hΓ)
  refine ⟨h1, ?_, fun H _ _ e he hr A κ hA hκ => h3 H e he hr A (fun h => h * κ) (fun x h => ?_) hκ⟩
  · rw [h2, finrank_multilinear]
    congr 1
    exact Finset.prod_congr rfl fun τ _ => by rw [(hfin τ).2.1, finrank_top]
  · ext v
    exact hA x v h
end GlobalTheory.DefFree
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
namespace GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Record
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem principal_last (h : HidaSetting R F) (hbig : ∀ k, Module.finrank ℚ D.host.E * D.R.r + 1 < D.host.g k) {i : Fin D.R.m}
    (hi : (i : ℕ) + 1 = D.R.m) : PrincipalCount R i ∧ Module.finrank ℂ (R.HW i (sg0 D A)).H = dK R i ∧
      ∀ g : G, g ≠ 1 → UnipAt R (R.eG g) → LinearMap.trace ℂ _ (R.gW i (sg0 D A) g) = 0 := by
  have hM := allPlus_last h hi
  haveI hfin : Finite (Cls R i) := class_set_finite _ _ D.sp.cm ℂ _ _ _ _ _ (unimod_last h hi).1 (unimod_last h hi).2
  haveI : Finite (Cl D.sp.cm (Wc D i).gram (lev D.sp.cm (Wc D i).gram (R.βW i) (flag1L (R.datWp i R.triv)))) := hfin
  haveI hne : Nonempty (Cls R i) := ⟨clsOf R i 1⟩
  obtain ⟨h1, h2, h3⟩ := principal_count (θ := R.θ) (R.MW i (sg0 D A)) (β := R.βW i) (L := R.datWp i R.triv) h.models.inf
    (D.sp.W_sig _) (fun τ => Or.inl (posDef_last hi τ)) hM (fun x => (levFn_eq_one_chainMember_flags_trivial i x).1) (gam_last h hbig hi)
  have hfd := fun τ => (GlobalTheory.DefLift.AllPlus.finite_smooth_irreducible D _ _ _ hM τ).1
  have hρ : 1 ≤ dimRho R i := by
    refine Finset.prod_pos (f := fun ρ => Module.finrank ℂ ((R.MW i (sg0 D A)).H ρ)) fun τ _ => ?_
    haveI := hfd τ
    haveI := ((R.MW i (sg0 D A)).ds τ).2.1
    exact Module.finrank_pos
  have hK : dK R i = Nat.card (Cls R i) * dimRho R i := h2
  obtain ⟨e1, e2, -⟩ := h.models.HW i (sg0 D A)
  refine ⟨⟨hfin, hne, gam_last h hbig hi, hfd, hρ, h1, hK, ?_⟩, ?_, fun g hg hn => ?_⟩
  · rw [hK]; exact Nat.mul_pos Nat.card_pos hρ
  · rw [dK, ← e2, LinearMap.finrank_range_of_inj e1]
  · have hl := GlobalTheory.GeoActRoad.levelLiftsExist_gridVertexSpaces h.lev i (R.eG g)
    refine h3 _ _ e1 e2 _ hl.choose (fun x v y => ?_) fun y e => hg ?_
    · rw [h.models.gW]
      show actG0 _ _ _ _ _ y = _
      unfold actG0
      rw [dif_pos hl, levChi, (levFn_eq_one_chainMember_flags_trivial i _).2, Units.val_one, inv_one, one_mul]
    · have hk := hl.choose_spec
      have := fixed_last h hbig hi (finU _ y) (finU _ hl.choose) hk.2.1 (by rw [coe_finU, hk.2.2]; exact hn)
        (by rw [← map_mul]; exact e)
      rw [coe_finU, hk.2.2] at this
      exact R.eG.injective (this.trans (map_one _).symm)
end Record
end GlobalTheory.DefFree
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
namespace GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Record
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem free_last (h : HidaSetting R F) (hbig : ∀ k, Module.finrank ℚ D.host.E * D.R.r + 1 < D.host.g k) {i : Fin D.R.m}
    (hi : (i : ℕ) + 1 = D.R.m) (b : Bool) : ActsFreely R F b i ∧ FreeCount R F b i := by
  obtain ⟨hP, hdim, htr⟩ := principal_last h hbig hi
  have htr' : ∀ g ∈ (F.lvl b).P, g ≠ 1 → LinearMap.trace ℂ _ (R.gW i (sg0 D A) g) = 0 :=
    fun g hg h1 => htr g h1 (unipAt_of_mem h b hg)
  have h0 : Nat.card (F.lvl b).P * d0 R F b i = dK R i := by
    rw [d0_eq h, ← hdim]
    exact GlobalTheory.T.card_mul_finrank_subgroupEigenspace_of_trace_vanishes G _ _ _ _ htr'
  refine ⟨⟨fun u hu => ?_, fun x κ hκ e => ?_⟩, ?_, h0, ?_⟩
  · obtain ⟨κ, -, h2, h3⟩ := GlobalTheory.GeoActRoad.levelLiftsExist_gridVertexSpaces h.lev i u
    have h3' : rTup (R.βW i) (R.datWp i (levB R F b)) (finE (Wc D i) κ) = u := h3
    exact ⟨finE (Wc D i) κ, ⟨h2, h3'.symm ▸ hu⟩, h3'⟩
  · refine fixed_last h hbig hi x κ hκ.1 ?_ e
    have h1 : R.eG.symm (rTup (R.βW i) (R.datWp i R.triv) (κ : GL (Fin (Wc D i).rank) (EAf D))) ∈ (F.lvl b).P := hκ.2
    have := unipAt_of_mem h b h1
    exact (R.eG.apply_symm_apply _).subst (motive := UnipAt R) this
  · rw [← hdim]
    exact GlobalTheory.T.free_monoidAlgebra_of_character_vanishes_off_one _ _ (repB R F b i) fun g hg => htr' g g.2 fun e => hg (Subtype.ext e)
  · have := hP.2.2.2.2.2.2.2
    rw [← h0] at this
    exact Nat.pos_of_mul_pos_left this
end Record
end GlobalTheory.DefFree
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
namespace GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem definiteFree : DefiniteFree := by
  intro D L hP G _ _ Pl0 T A Ks _ _ _ R F h i hi
  have hbig := fun k => (GlobalTheory.T.typePrime_large_and_one_mod_sixteen_q_d D L hP k).1
  exact ⟨(principal_last h hbig hi).1, free_last h hbig hi⟩
end GlobalTheory.DefFree
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
namespace GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Classical GlobalTheory.BadShare
theorem definiteGoodShare (hG : GlobalTheory.Published.GreenCuspidal) : DefiniteGoodShare := by
  intro eps heps
  by_cases h1 : eps ≤ 1
  swap
  · exact ⟨0, fun D L _ he => absurd (by have := L.sc.eps_lt; linarith) h1⟩
  obtain ⟨x₀, hx₀⟩ := UpperTheory.Win.badShare_win eps 5 heps h1
  refine ⟨max (max x₀ (Real.exp 209)) 16, fun D L hP he hx hS hE G _ _ Pl0 T A Ks _ _ _ R F h i hi b => ?_⟩
  subst he
  have hnum := GlobalTheory.T.typePrime_large_and_one_mod_sixteen_q_d D L hP
  have hbig := fun k => (hnum k).1
  obtain ⟨hPC, hdim, htr⟩ := principal_last h hbig hi
  have hd0 := (free_last h hbig hi b).2.2.2
  have hsz := GlobalTheory.sizes_record_at L hS 5 le_rfl ((le_max_right _ _).trans hx)
  have hr : 0 < D.R.r := by have := (hsz 0).2.2.2.2.1; omega
  have hτ : ∀ k : Fin 2, ∃ τ : (ZMod (D.host.g k))[X] → GG (D.host.g k) D.R.r → ℂ, IsSeries τ ∧
      ∀ f ∈ sqSet (D.host.g k) D.R.r, ∀ x, (D.ntypes.eSer k f).coeff x = zc (τ f) x := by
    intro k
    obtain ⟨Lb, -, hLb⟩ := hE k
    obtain ⟨τ, h1, h2⟩ := GlobalTheory.T.exists_genericSeries_squarefreeLabels hG.green (D.host.g k) Lb D.R.r
      (le_trans (by norm_num) (hnum k).2.2.2.2.2.2.2.2) hr
    exact ⟨τ, h1, fun f hf x => by rw [hLb]; convert h2 f hf x⟩
  choose τ hτ1 hτ2 using hτ
  obtain ⟨Φ, L₁, L₂, l1, l2, l3, l4⟩ := GlobalTheory.T.levels_read_on_product_primeFieldGL D G Pl0 T A Ks R F h.grp b
  have hez := GlobalTheory.T.coeff_e0_eq_eGood_mul_eGood D τ (fun k f hf x => by convert hτ2 k f hf x)
  set c : GProd D → ℂ := tens2 (eGood (fun _ => τ 0) (D.nd.chiT 0)) (eGood (fun _ => τ 1) (D.nd.chiT 1)) with hc
  have hcΦ : ∀ g, c (Φ g) = RealDat.eC (A := A) (sg0 D A) g := by
    intro g
    let γ : G0g D.nd := fun kv => match kv with
      | ⟨0, v⟩ => (Φ g).1 v
      | ⟨1, v⟩ => (Φ g).2 v
    rw [RealDat.eC, sign_at_base_place_eq_embedding R, l4 g γ (fun _ => rfl) (fun _ => rfl), hez γ]
    rfl
  have p0 := eGood_isProj_central _ _ _ _ (fun _ : D.nd.PlG 0 => τ 0) (D.nd.chiT 0) fun _ => hτ1 0
  have p1 := eGood_isProj_central _ _ _ _ (fun _ : D.nd.PlG 1 => τ 1) (D.nd.chiT 1) fun _ => hτ1 1
  have hcc : conv c c = c := (Basic.isProj_tens2 p0.1 p1.1).1
  have hcz : ∀ a, conv c a = conv a c := central_tens2 p0.2 p1.2
  obtain ⟨r1, r2⟩ := GlobalTheory.T.range_levelIdempotentProduct_and_centralProduct _ _ _ _ _ G _ Φ L₁ L₂ (F.lvl b).P (fun g => ((chiB F b g : ℂˣ) : ℂ)) (R.gW i (sg0 D A)) c l1
    (fun g => by rw [← l2 g, ← sign_at_base_place_eq_embedding R]; rfl) hcc hcz
  haveI : Nontrivial (R.HW i (sg0 D A)).H := Module.finrank_pos_iff.1 (by rw [hdim]; exact hPC.2.2.2.2.2.2.2)
  have hcount : CountAt (M := (R.HW i (sg0 D A)).H) ((R.gW i (sg0 D A)).comp Φ.symm.toMonoidHom) 0 := by
    refine Basic.countAt_of_trace_eq_zero _ fun γ hγ hu => ?_
    obtain ⟨g, rfl⟩ := Φ.surjective γ
    have := htr g (fun e => hγ (by rw [e, map_one])) (l3 g hu)
    simpa using this
  have hx1 := L.sc.one_lt_alt
  have hre : L.sc.x ^ L.sc.eps ≤ (D.R.r : ℝ) := by
    have a1 : L.sc.x ^ L.sc.eps ≤ L.sc.x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have a2 := (hsz 0).2.1
    have a3 : D.R.f ≤ D.R.r := by
      have b1 : D.R.f ≤ D.R.k := D.R.f_le_k
      have := D.R.two_le_m
      unfold Ranks.r; omega
    have a4 : (D.R.f : ℝ) ≤ D.R.r := by exact_mod_cast a3
    rw [Real.rpow_two] at a1
    linarith
  obtain ⟨del, -, hdel, hsh⟩ := hx₀ L.sc.x (((le_max_left _ _).trans (le_max_left _ _)).trans hx) L.sc.ez
    L.sc.ez_le _ _ D.R.r D.R.m D.host.q D.host.d D.R.f
    (D.nd.PlG 0) (D.nd.PlG 1) (D.nd.card_PlG 0) (D.nd.card_PlG 1) (hnum 0).2 (hnum 1).2 (hsz 0).1 (hsz 1).1
    (by rw [Real.rpow_two]; exact (hsz 0).2.1) (hsz 0).2.2.1 (hsz 0).2.2.2.1 hre (hsz 0).2.2.2.2.2.1
    (UpperTheory.Win.fm_div_min_le L hP hS (((le_max_right _ _).trans (le_max_left _ _)).trans hx))
    L₁ L₂ (fun _ => τ 0) (fun _ => τ 1) (fun _ => hτ1 0) (fun _ => hτ1 1) (D.nd.chiT 0) (D.nd.chiT 1) _ _ hcount
  have hsum : ∑ g : G, c (Φ g) • R.gW i (sg0 D A) g = ∑ g : G, RealDat.eC (A := A) (sg0 D A) g • R.gW i (sg0 D A) g :=
    Finset.sum_congr rfl fun g _ => by rw [hcΦ g]
  rw [hsum] at r2
  rw [rk, rk, r1, r2, ← d0_eq h, ← dGood_eq h] at hsh
  have hd0' : (1 : ℝ) ≤ d0 R F b i := by exact_mod_cast hd0
  have hlt : Real.exp (-(L.sc.x ^ (L.sc.ez / 7))) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (Real.rpow_pos_of_pos (by linarith) _))
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hsh, mul_pos (by linarith) (by linarith)⟩
end GlobalTheory.DefFree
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (hG : GlobalTheory.Published.GreenCuspidal) : GoodVectorsDefinite := by
  exact ⟨definiteFree, definiteGoodShare hG⟩
