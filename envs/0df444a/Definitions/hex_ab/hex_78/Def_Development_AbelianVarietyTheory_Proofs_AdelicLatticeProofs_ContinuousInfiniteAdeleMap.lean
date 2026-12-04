-- Prove2me | Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T12:48:50.661678+00:00
-- url     : https://prove2.me/theorems/ab78c8fc-c1e6-5382-8f77-2d4edbaa8a3e
-- title:
--   Continuous Infinite Adele Map
-- statement:
--   Definitions and structural lemmas for Continuous Infinite Adele Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ContinuousInfiniteAdeleMap.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_98.hex_30.Thm_Formalism_UG_P_levelaf_decomp
import Theorems.hex_3e.hex_4e.Thm_Formalism_UG_P_levelaf_tmul_mem
import Theorems.hex_2a.hex_9e.Thm_GlobalTheory_AdSplit_exists_adele_equiv
import Theorems.hex_f0.hex_f3.Thm_GlobalTheory_AdeleBaseChange_exists_toAd
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_49.hex_6e.Thm_GlobalTheory_AdeleBaseChange_map_mem_int
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_AdeleBaseChange_map_surjective
import Theorems.hex_d9.hex_3c.Thm_GlobalTheory_AdeleBaseChange_mem_int_of_map
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_67.hex_d6.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_infiniteAdeleRing_of_numberField_field
import Theorems.hex_03.hex_24.Thm_GlobalTheory_CharTransport_locMap_eq
import Theorems.hex_92.hex_4f.Thm_GlobalTheory_HeckeTensorRead_exists_infinite_equiv
import Theorems.hex_40.hex_89.Thm_GlobalTheory_IdemSupport_cO_cO
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_46.hex_19.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_embedding_conj
import Theorems.hex_25.hex_09.Thm_GlobalTheory_InfAdeleCM_bijective
import Theorems.hex_05.hex_b4.Thm_GlobalTheory_PlaceIdem_sig_sig
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
namespace GlobalTheory.UnitaryHeckeBaseChange
section Iso
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def toAdele : AE F E →+* AdeleRing (𝓞 E) E :=
  letI : Algebra F (AdeleRing (𝓞 E) E) :=
    ((algebraMap E (AdeleRing (𝓞 E) E)).comp (algebraMap F E)).toAlgebra
  (Algebra.TensorProduct.productMap
    (⟨adeleMap F E, fun x => adeleMap_algebraMap F E x⟩ : AF F →ₐ[F] AdeleRing (𝓞 E) E)
    (⟨algebraMap E _, fun _ => rfl⟩ : E →ₐ[F] AdeleRing (𝓞 E) E)).toRingHom
variable {F E}
theorem toAdele_tmul (a : AF F) (x : E) :
    toAdele F E (a ⊗ₜ[F] x) = adeleMap F E a * algebraMap E _ x := rfl
theorem toAdele_incA (x : E) : toAdele F E (incA F E x) = algebraMap E _ x := by
  change toAdele F E ((1 : AF F) ⊗ₜ[F] x) = _
  rw [toAdele_tmul, map_one, one_mul]
theorem toAdele_algebraMap (a : AF F) : toAdele F E (algebraMap (AF F) (AE F E) a) = adeleMap F E a := by
  change toAdele F E (a ⊗ₜ[F] (1 : E)) = _
  rw [toAdele_tmul, map_one, mul_one]
variable (F E)
theorem continuous_toAdele : Continuous (toAdele F E) := by
  haveI : IsModuleTopology (AF F) (AE F E) := ⟨rfl⟩
  refine IsModuleTopology.continuous_of_ringHom (R := AF F) (toAdele F E) ?_
  exact (continuous_adeleMap F E).congr fun a => (toAdele_algebraMap a).symm
theorem continuous_infiniteAdeleMap : Continuous (infiniteAdeleMap F E) :=
  continuous_fst.comp ((continuous_adeleMap F E).comp (Continuous.prodMk_left (0 : FiniteAdeleRing (𝓞 F) F)))
theorem exists_finite : ∃ ι : Af F ⊗[F] E →+* FiniteAdeleRing (𝓞 E) E, Function.Bijective ι ∧
    (∀ z, (toAdele F E z).2 = ι (finPart F E z)) ∧
    ∀ y, y ∈ intAE F E ↔ ∀ Q, ι y Q ∈ Q.adicCompletionIntegers E := by
  obtain ⟨ι, hι⟩ := GlobalTheory.AdeleBaseChange.exists_toAd F E
  let c := Algebra.TensorProduct.comm F (Af F) E
  refine ⟨ι.comp c.toRingEquiv.toRingHom, Function.Bijective.comp (g := ι)
    ⟨GlobalTheory.AdeleBaseChange.map_injective hι, GlobalTheory.AdeleBaseChange.map_surjective hι⟩ c.bijective,
    fun z => ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · induction z using TensorProduct.induction_on with
    | zero => rw [RingHom.map_zero, RingHom.map_zero, RingHom.map_zero]; rfl
    | add x y hx hy => rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, ← hx, ← hy]; rfl
    | tmul a x =>
      change _ = ι (x ⊗ₜ[F] a.2)
      rw [toAdele_tmul, hι, mul_comm]
      refine FiniteAdeleRing.ext _ fun Q => ?_
      change _ = _ * GlobalTheory.AdeleBaseChange.locMap F Q _
      rw [GlobalTheory.CharTransport.locMap_eq]
      rfl
  · have : intAE F E ≤ (Formalism.L2.DIV.RInt F E).toAddSubgroup.comap c.toRingEquiv.toRingHom.toAddMonoidHom := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨a, ha, x, rfl⟩
      exact Formalism.UG.P.levelaf_tmul_mem x ha
    exact GlobalTheory.AdeleBaseChange.map_mem_int hι (this hy)
  · have hz := GlobalTheory.AdeleBaseChange.mem_int_of_map hι (y := c y) hy
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 E)
    obtain ⟨r, hr, e⟩ := Formalism.UG.P.levelaf_decomp g hg hz
    have : y = ∑ j, r j ⊗ₜ[F] (g j : E) := by
      apply c.injective
      rw [map_sum]
      exact e
    rw [this]
    exact sum_mem fun j _ => AddSubgroup.subset_closure ⟨r j, hr j, g j, rfl⟩
variable {F E}
theorem bijective_toAdele {σ : E →ₐ[F] E} (h : IsCMExt F E σ) : Function.Bijective (toAdele F E) := by
  obtain ⟨ι, hb, h1, -⟩ := exists_finite F E
  obtain ⟨j, hjc, -, hj⟩ := GlobalTheory.HeckeTensorRead.exists_infinite_equiv F E σ h
  obtain ⟨s, hs, -⟩ := GlobalTheory.AdSplit.exists_adele_equiv F E
  haveI : IsModuleTopology (Ainf F) (Ainf F ⊗[F] E) := ⟨rfl⟩
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_infiniteAdeleRing_of_numberField_field E
  have hj1 : ∀ a : Ainf F, j (a ⊗ₜ[F] (1 : E)) = infiniteAdeleMap F E a := by
    have hc : Continuous fun a : Ainf F => j (a • (1 : Ainf F ⊗[F] E)) :=
      hjc.comp (f := fun a : Ainf F => a • (1 : Ainf F ⊗[F] E)) (by fun_prop)
    have := (InfiniteAdeleRing.denseRange_algebraMap F).equalizer hc (continuous_infiniteAdeleMap F E)
      (funext fun k => by
        change j (algebraMap F (Ainf F) k • (1 : Ainf F ⊗[F] E)) = infiniteAdeleMap F E (algebraMap F _ k)
        rw [algebraMap_smul, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_smul, hj,
          ← Algebra.algebraMap_eq_smul_one]
        exact (congrArg Prod.fst (adeleMap_algebraMap F E k)).symm)
    intro a
    rw [← congrFun this a, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h2 : ∀ z, (toAdele F E z).1 = j (s z).1 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [RingHom.map_zero, s.map_zero]; exact j.map_zero.symm
    | add x y hx hy =>
      rw [RingHom.map_add, s.map_add]
      exact (congrArg₂ (· + ·) hx hy).trans (j.map_add _ _).symm
    | tmul a x =>
      rw [(hs _).1]
      change _ = j (a.1 ⊗ₜ[F] x)
      have : (a.1 ⊗ₜ[F] x : Ainf F ⊗[F] E) = (a.1 ⊗ₜ[F] 1) * (1 ⊗ₜ[F] x) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [this, map_mul, hj, hj1]
      rfl
  have e : ⇑(toAdele F E) = Prod.map j ι ∘ s := funext fun z =>
    Prod.ext (h2 z) ((h1 z).trans (congrArg ι (hs z).2.symm))
  rw [e]
  exact (j.bijective.prodMap hb).comp s.bijective
def adeleEquiv {σ : E →ₐ[F] E} (h : IsCMExt F E σ) : AE F E ≃+* AdeleRing (𝓞 E) E :=
  RingEquiv.ofBijective (toAdele F E) (bijective_toAdele h)
theorem continuous_adeleEquiv_symm {σ : E →ₐ[F] E} (h : IsCMExt F E σ) : Continuous (adeleEquiv h).symm := by
  haveI : IsModuleTopology (AF F) (AE F E) := ⟨rfl⟩
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  haveI := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele F
  haveI := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele E
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField E
  obtain ⟨e0⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := F) (E := E) (AF F)
  haveI : LocallyCompactSpace (AE F E) := e0.isClosedEmbedding.locallyCompactSpace
  haveI : SecondCountableTopology (AE F E) := e0.secondCountableTopology
  have hc : Continuous (adeleEquiv h) := continuous_toAdele F E
  have ho : IsOpenMap (adeleEquiv h) :=
    AddMonoidHom.isOpenMap_of_sigmaCompact (adeleEquiv h).toAddEquiv.toAddMonoidHom (adeleEquiv h).surjective hc
  exact ((adeleEquiv h).toEquiv.toHomeomorphOfContinuousOpen hc ho).symm.continuous
end Iso
section CM
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem isCMExtension_of (h : IsCMExt F E σ) : IsCMExtension F E :=
  ⟨h.1, h.2.1, { finrank_eq_two' := h.2.2.1 }⟩
theorem isCMExt_iff (σ : E →ₐ[F] E) :
    IsCMExt F E σ ↔ ∃ _ : IsCMExtension F E, σ = (conj F E : E →ₐ[F] E) := by
  constructor
  · intro h
    haveI := isCMExtension_of h
    refine ⟨this, AlgHom.ext fun x => ?_⟩
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    exact τ.injective ((h.2.2.2 τ x).trans (embedding_conj F E τ x).symm)
  · rintro ⟨h, rfl⟩
    exact ⟨h.totallyReal, h.totallyComplex, h.quadratic.finrank_eq_two, embedding_conj F E⟩
theorem sig_sig (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by
  obtain ⟨_, rfl⟩ := (isCMExt_iff σ).1 h
  exact conj_conj F E x
abbrev adeleConj (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsCMExtension F E] : AdeleRing (𝓞 E) E →+* AdeleRing (𝓞 E) E :=
  @adeleMap E E _ _ _ _ (conj F E).toRingEquiv.toRingHom.toAlgebra
def cO (σ : E →ₐ[F] E) : 𝓞 E →+* 𝓞 E := RingOfIntegers.mapRingHom σ.toRingHom
theorem cO_cO (h : IsCMExt F E σ) (x : 𝓞 E) : cO σ (cO σ x) = x :=
  RingOfIntegers.ext (sig_sig h x)
def cP (h : IsCMExt F E σ) (P : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) :=
  HeightOneSpectrum.comap (cO σ) (fun x => ⟨_, cO_cO h x⟩) P
end CM
section Idem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def IsIndicator (S : Set (HeightOneSpectrum (𝓞 E))) (a : AdeleRing (𝓞 E) E) : Prop :=
  a.1 = 0 ∧ (∀ Q ∈ S, a.2 Q = 1) ∧ ∀ Q ∉ S, a.2 Q = 0
def Comparison₂ (F : Type) [Field F] [NumberField F] [Algebra F E] (P : HeightOneSpectrum (𝓞 E)) (e : AE F E) : Prop :=
  ∀ x : 𝓞 E, x ≠ 0 → (x ∈ P.asIdeal ↔ finPart F E (e * incA F E ((x : E)⁻¹)) ∉ intAE F E)
variable (h : IsCMExt F E σ)
include h
end Idem
section Chars
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (F E) in

def toIdele : (AE F E)ˣ →* Idele E := Units.map (toAdele F E).toMonoidHom
theorem toIdele_principal (x : Eˣ) :
    toIdele F E (Units.map (incA F E).toMonoidHom x) = principalIdele E x := Units.ext (toAdele_incA (x : E))
def ideleEquiv (h : IsCMExt F E σ) : (AE F E)ˣ ≃ₜ* Idele E :=
  { Units.mapEquiv (adeleEquiv h).toMulEquiv with
    continuous_toFun := Continuous.units_map (toAdele F E).toMonoidHom (continuous_toAdele F E)
    continuous_invFun :=
      Continuous.units_map (adeleEquiv h).symm.toRingHom.toMonoidHom (continuous_adeleEquiv_symm h) }
variable (F) in

def pull (χ : UnitaryHeckeChar E) : (AE F E)ˣ →* Circle := χ.toHom.comp (toIdele F E)
theorem isHeckeChar_pull (χ : UnitaryHeckeChar E) : IsHeckeChar F E (pull F χ) :=
  ⟨χ.continuous_toHom.comp (Continuous.units_map (toAdele F E).toMonoidHom (continuous_toAdele F E)),
    fun x => (congrArg χ.toHom (toIdele_principal x)).trans (χ.map_principal x)⟩
def heckeEquiv (h : IsCMExt F E σ) :
    UnitaryHeckeChar E ≃ {χ : (AE F E)ˣ →* Circle // IsHeckeChar F E χ} where
  toFun χ := ⟨pull F χ, isHeckeChar_pull χ⟩
  invFun χ := ⟨χ.1.comp (ideleEquiv h).symm.toMulEquiv.toMonoidHom, χ.2.1.comp (ideleEquiv h).symm.continuous,
    fun x => by
      rw [← toIdele_principal (F := F), ← χ.2.2 x]
      exact congrArg χ.1 ((ideleEquiv h).symm_apply_apply _)⟩
  left_inv χ := UnitaryHeckeChar.ext (MonoidHom.ext fun x => congrArg χ.toHom ((ideleEquiv h).apply_symm_apply x))
  right_inv χ := Subtype.ext (MonoidHom.ext fun x => congrArg χ.1 ((ideleEquiv h).symm_apply_apply x))
variable (h : IsCMExt F E σ)
include h
end Chars
end GlobalTheory.UnitaryHeckeBaseChange


