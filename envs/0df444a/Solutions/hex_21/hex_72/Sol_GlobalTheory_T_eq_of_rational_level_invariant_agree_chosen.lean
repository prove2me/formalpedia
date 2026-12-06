-- Prove2me | solution 1 for GlobalTheory.T.eq_of_rational_level_invariant_agree_chosen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:26:38.518507+00:00
-- url     : https://prove2.me/submissions/d7f8396b-f7e7-45bd-9162-235a5c349d6a

import Mathlib
import Definitions.hex_0f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfRationalLevelInvariantAgreeChosen
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelThetaSpan
import Definitions.hex_81.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsVacuaAndMultipliers
import Definitions.hex_b2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsAdelicMatrix
import Definitions.hex_be.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilPairLevelTrivialMapsLevelVectorStatement
import Definitions.hex_51.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelDatumVectorEqThetaOfTestFunctionStatement
import Definitions.hex_38.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTrivialAtLevelUnitaryTransportSelfDualStatement
import Definitions.hex_db.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevelStatement
import Definitions.hex_97.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeriesStatement
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_a7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLawsStatement
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompAtOfFin
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_d8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfRationalLevelInvariantAgreeChosenStatement
import Theorems.hex_48.hex_24.Thm_GlobalTheory_Ker_Red_fmt_one
import Theorems.hex_2b.hex_92.Thm_GlobalTheory_Ker_Red_isMov_one
import Theorems.hex_1c.hex_91.Thm_GlobalTheory_Ker_Red_levK_one
import Theorems.hex_b7.hex_b2.Thm_GlobalTheory_Member_RatElt_rational_elements
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_96.hex_f6.Thm_GlobalTheory_T_finiteAdelicLatticeTransport_laws
import Theorems.hex_87.hex_b4.Thm_GlobalTheory_T_level_group_congruent_of_two_lattice_moves
import Theorems.hex_91.hex_5b.Thm_GlobalTheory_T_rational_unitary_group_structure
import Theorems.hex_7a.hex_18.Thm_GlobalTheory_T_self_dual_lattices_at_level
import Theorems.hex_d0.hex_80.Thm_GlobalTheory_UnRep_exists_rep_suppSplit
import Theorems.hex_23.hex_bf.Thm_GlobalTheory_UnRep_idempotent_adeles_small_matrices
import Theorems.hex_9c.hex_02.Thm_GlobalTheory_UnitarySplit_finHom_mem
import Theorems.hex_4e.hex_5f.Thm_GlobalTheory_UnitarySplit_parts_inj
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_UnitarySplit_real_finite_split
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
namespace GlobalTheory.Ker.CutAt
section General
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.SplitRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]
theorem isUnA_mul (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (a b : Matrix (Fin n) (Fin n) (RA F E))
    (ha : IsUnA c G a) (hb : IsUnA c G b) : IsUnA c G (a * b) := by
  intro x y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (ha _ _).trans (hb x y)
end General
end GlobalTheory.Ker.CutAt
end
section
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
namespace GlobalTheory.UnRep.SmallMat
open GlobalTheory.AdLat.Translate
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
theorem exists_indicator (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ e : FiniteAdeleRing (𝓞 F) F, (∀ v ∈ S, e v = 1) ∧ ∀ v ∉ S, e v = 0 := by
  classical
  refine ⟨⟨fun v => if v ∈ S then 1 else 0, Filter.Eventually.of_forall fun v => ?_⟩,
    fun v hv => if_pos hv, fun v hv => if_neg hv⟩
  beta_reduce
  split_ifs
  · exact one_mem (v.adicCompletionIntegers F)
  · exact zero_mem (v.adicCompletionIntegers F)
end GlobalTheory.UnRep.SmallMat
end
section
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.UnRep.SplitRep
theorem mix_val {R : Type} [CommRing R] {n : ℕ} (ε : R) (hε : ε * ε = ε) (κ : GL (Fin n) R) :
    (mix ε hε κ).1 = ε • κ.1 + (1 - ε) • (1 : Matrix (Fin n) (Fin n) R) := rfl
end GlobalTheory.UnRep.SplitRep
end
end
section
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.UnRep.SplitRep
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
theorem _root_.GlobalTheory.UnRep.SplitRep.isUnA_mix (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (ε : _root_.GlobalTheory.AdLat.RA F E) (hε : ε * ε = ε)
    (hs : _root_.GlobalTheory.AdLat.sg (FiniteAdeleRing (𝓞 F) F) c ε = ε) (κ : GL (Fin n) (_root_.GlobalTheory.AdLat.RA F E)) (hκ : _root_.GlobalTheory.UnRep.IsUnA c G κ.1) :
    _root_.GlobalTheory.UnRep.IsUnA c G (_root_.GlobalTheory.UnRep.SplitRep.mix ε hε κ).1 := by
  intro x y
  have hκxy := hκ x y
  unfold _root_.GlobalTheory.AdLat.hermA at hκxy ⊢
  rw [_root_.GlobalTheory.UnRep.SplitRep.mix_val]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, map_add, map_mul, map_sub, map_one, hs]
  set σ := _root_.GlobalTheory.AdLat.sg (FiniteAdeleRing (𝓞 F) F) c
  calc _ = ε * (∑ a, ∑ b, (κ.1 *ᵥ x) a * 1 ⊗ₜ[F] G a b * σ ((κ.1 *ᵥ y) b)) +
        (1 - ε) * (∑ a, ∑ b, x a * 1 ⊗ₜ[F] G a b * σ (y b)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        linear_combination ((κ.1 *ᵥ x) a * 1 ⊗ₜ[F] G a b * σ ((κ.1 *ᵥ y) b) -
          (κ.1 *ᵥ x) a * 1 ⊗ₜ[F] G a b * σ (y b) - x a * 1 ⊗ₜ[F] G a b * σ ((κ.1 *ᵥ y) b) +
          x a * 1 ⊗ₜ[F] G a b * σ (y b)) * hε
    _ = _ := by rw [hκxy]; ring
end GlobalTheory.UnRep.SplitRep
end
end
section
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.UnRep.SplitRep
theorem mix_inv_val {R : Type} [CommRing R] {n : ℕ} (ε : R) (hε : ε * ε = ε) (κ : GL (Fin n) R) :
    ((mix ε hε κ)⁻¹).1 = ε • (κ⁻¹).1 + (1 - ε) • (1 : Matrix (Fin n) (Fin n) R) := rfl
end GlobalTheory.UnRep.SplitRep
end
end
section
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.UnRep.SplitRep
open scoped TensorProduct Matrix
theorem _root_.GlobalTheory.UnRep.SplitRep.mix_mul_mix {R : Type} [CommRing R] {n : ℕ} (ε : R) (hε : ε * ε = ε)
    (hε' : (1 - ε) * (1 - ε) = 1 - ε) (κ : GL (Fin n) R) :
    (_root_.GlobalTheory.UnRep.SplitRep.mix ε hε κ).1 * (_root_.GlobalTheory.UnRep.SplitRep.mix (1 - ε) hε' κ).1 = κ.1 := by
  rw [_root_.GlobalTheory.UnRep.SplitRep.mix_val, _root_.GlobalTheory.UnRep.SplitRep.mix_val]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one]
  linear_combination (norm := module) hε • ((2 : R) • κ.1 - κ.1 * κ.1 - 1)
end GlobalTheory.UnRep.SplitRep
end
end
section
namespace GlobalTheory.Ker.CutAt
section General
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.SplitRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
theorem exists_cut (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (hG : IsHermForm c G)
    (h2 : Module.finrank F E = 2) (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (M : ℕ) (hM : 0 < M)
    (g : GL (Fin n) (RA F E)) (hg : IsUnA c G g.1) :
    ∃ (γ : GL (Fin n) E) (h k : GL (Fin n) (RA F E)) (e : FiniteAdeleRing (𝓞 F) F),
      IsUnE c G γ.1 ∧ IsUnA c G h.1 ∧ IsUnA c G k.1 ∧ g.1 = fm F γ.1 * h.1 * k.1 ∧
      (∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal → e v = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ I ≤ v.asIdeal → e v = 0) ∧
      (e ⊗ₜ[F] (1 : E) : RA F E) • (h.1 - 1) = 0 ∧ (e ⊗ₜ[F] (1 : E) : RA F E) • (k.1 - 1) = k.1 - 1 ∧
      (∀ z ∈ hat F (L : Set (Fin n → E)), ∃ w ∈ hat F (L : Set (Fin n → E)), k.1 *ᵥ z - z = M • w) ∧
      ∀ z ∈ hat F (L : Set (Fin n → E)), (k⁻¹).1 *ᵥ z ∈ hat F (L : Set (Fin n → E)) := by
  classical

  have ha0 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have haI : ((Ideal.absNorm I : ℕ) : 𝓞 F) ∈ I := Ideal.absNorm_mem I
  have hN : 0 < M * Ideal.absNorm I := Nat.mul_pos hM (Nat.pos_of_ne_zero ha0)
  obtain ⟨γ, h₀, k₀, hγ, hh₀, hk₀, hg_eq, ⟨e₀, -, -, he₀s, he₀h⟩, hk₀c, hk₀i⟩ :=
    GlobalTheory.UnRep.exists_rep_suppSplit F E c n G hG h2 L hfg hsp g (M * Ideal.absNorm I) hg hN

  have hfin : {v : HeightOneSpectrum (𝓞 F) | I ≤ v.asIdeal}.Finite := by
    have h0 : I ≠ 0 := hI
    simpa [Ideal.dvd_iff_le] using Ideal.finite_factors h0
  obtain ⟨e, he1, he0⟩ := GlobalTheory.UnRep.SmallMat.exists_indicator (F := F) hfin.toFinset
  have he1' : ∀ v : HeightOneSpectrum (𝓞 F), I ≤ v.asIdeal → e v = 1 :=
    fun v hv => he1 v (by simpa using hv)
  have he0' : ∀ v : HeightOneSpectrum (𝓞 F), ¬ I ≤ v.asIdeal → e v = 0 :=
    fun v hv => he0 v (by simpa using hv)
  have hee : e * e = e := by
    ext v
    by_cases hv : I ≤ v.asIdeal
    · simp [he1' v hv]
    · simp [he0' v hv]
  have hee₀ : e * e₀ = 0 := by
    ext v
    by_cases hv : I ≤ v.asIdeal
    · have : e₀ v = 0 := by
        by_contra hne
        apply (he₀s v hne).2
        rw [Nat.cast_mul]
        exact Ideal.mul_mem_left _ _ (hv haI)
      simp [this]
    · simp [he0' v hv]
  have hint : ∀ b : FiniteAdeleRing (𝓞 F) F, (∀ v, b v ∈ v.adicCompletionIntegers F) →
      ∀ z ∈ hat F (L : Set (Fin n → E)), (b ⊗ₜ[F] (1 : E)) • z ∈ hat F (L : Set (Fin n → E)) :=
    (GlobalTheory.UnRep.idempotent_adeles_small_matrices F E n L hfg hsp).2.2.2.2
  have he_int : ∀ v, e v ∈ v.adicCompletionIntegers F := by
    intro v
    by_cases hv : I ≤ v.asIdeal
    · rw [he1' v hv]; exact one_mem _
    · rw [he0' v hv]; exact zero_mem _
  have he_int' : ∀ v, (1 - e) v ∈ v.adicCompletionIntegers F := by
    intro v
    by_cases hv : I ≤ v.asIdeal
    · simp [he1' v hv]
    · simp [he0' v hv]
  set ε : RA F E := e ⊗ₜ[F] (1 : E) with hεdef
  have hε : ε * ε = ε := by
    rw [hεdef, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hee]
  have hε1 : (1 - ε) * (1 - ε) = 1 - ε := by
    have : (1 - ε) * (1 - ε) = 1 - 2 * ε + ε * ε := by ring
    rw [this, hε]; ring
  have hε2 : (1 - (1 - ε)) * (1 - (1 - ε)) = 1 - (1 - ε) := by
    rw [sub_sub_cancel, hε]
  have hεc : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, hε, sub_self]
  have h1ε : 1 - ε = (1 - e) ⊗ₜ[F] (1 : E) := by
    rw [TensorProduct.sub_tmul, ← Algebra.TensorProduct.one_def]
  have hsε : sg (FiniteAdeleRing (𝓞 F) F) c ε = ε := by
    simp [hεdef, sg, Algebra.TensorProduct.map_tmul]
  have hs1 : sg (FiniteAdeleRing (𝓞 F) F) c (1 - ε) = 1 - ε := by
    rw [map_sub, map_one, hsε]
  have hs2 : sg (FiniteAdeleRing (𝓞 F) F) c (1 - (1 - ε)) = 1 - (1 - ε) := by
    rw [map_sub, map_one, hs1]
  set X := mix (1 - ε) hε1 k₀ with hXdef
  set Y := mix (1 - (1 - ε)) hε2 k₀ with hYdef
  have hX : X.1 - 1 = (1 - ε) • (k₀.1 - 1) := by
    rw [hXdef, mix_val]
    simp only [sub_sub_cancel, smul_sub, sub_smul, one_smul]
    abel
  have hY : Y.1 - 1 = ε • (k₀.1 - 1) := by
    rw [hYdef, mix_val]
    simp only [sub_sub_cancel, smul_sub, sub_smul, one_smul]
    abel
  have hεh : ε • (h₀.1 - 1) = 0 := by
    rw [← he₀h, smul_smul]
    have : ε * (e₀ ⊗ₜ[F] (1 : E)) = 0 := by
      rw [hεdef, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hee₀, TensorProduct.zero_tmul]
    rw [this, zero_smul]
  refine ⟨γ, h₀ * X, Y, e, hγ, ?_, ?_, ?_, he1', he0', ?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul]
    exact isUnA_mul c G _ _ hh₀ (isUnA_mix c G (1 - ε) hε1 hs1 k₀ hk₀)
  · exact isUnA_mix c G _ hε2 hs2 k₀ hk₀
  · rw [hg_eq, hXdef, hYdef]
    simp only [Units.val_mul, mul_assoc, mix_mul_mix]
  · have : (h₀ * X).1 - 1 = (h₀.1 - 1) * X.1 + (X.1 - 1) := by
      rw [Units.val_mul, sub_mul, one_mul]; abel
    rw [this, smul_add, hX, smul_smul, hεc, zero_smul, add_zero, ← smul_mul_assoc, hεh, zero_mul]
  · rw [hY, smul_smul, hε]
  · intro z hz
    obtain ⟨w, hw, hkw⟩ := hk₀c z hz
    refine ⟨ε • (Ideal.absNorm I • w), hint e he_int _ (AddSubgroup.nsmul_mem _ hw _), ?_⟩
    have : Y.1 *ᵥ z - z = (Y.1 - 1) *ᵥ z := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [this, hY, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hkw, mul_smul, smul_comm]
  · intro z hz
    rw [hYdef, mix_inv_val]
    simp only [sub_sub_cancel]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1ε]
    exact AddSubgroup.add_mem _ (hint e he_int _ (hk₀i z hz)) (hint _ he_int' z hz)
end General
end GlobalTheory.Ker.CutAt
end
section
namespace GlobalTheory.Ker.CutAt
section General
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.SplitRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]
theorem nsmul_mem_hat (L : Submodule (𝓞 E) (Fin n → E)) (M : ℕ) (J : Ideal (𝓞 E)) (hM : (M : 𝓞 E) ∈ J)
    {z : Fin n → RA F E} (hz : z ∈ hat F (L : Set (Fin n → E))) :
    M • z ∈ hat F ((J • L : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E)) := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, x, hx, rfl⟩ := hz
    apply AddSubgroup.subset_closure
    refine ⟨a, ha, (M : 𝓞 E) • x, Submodule.smul_mem_smul hM hx, ?_⟩
    funext i
    rw [Pi.smul_apply, Pi.smul_apply, Nat.cast_smul_eq_nsmul, TensorProduct.tmul_smul]
  | zero => simp
  | add x y _ _ hx hy => simpa [smul_add] using AddSubgroup.add_mem _ hx hy
  | neg x _ hx => simpa [smul_neg] using AddSubgroup.neg_mem _ hx
end General
end GlobalTheory.Ker.CutAt
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.UnitarySplit
section Gen
open Formalism.UG
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]
theorem val_bc (p : R →+* A) (g : GL n R) : ((bc p g : GL n A) : Matrix n n A) = (g : Matrix n n R).map p := rfl
end Gen
end GlobalTheory.UnitarySplit
end
section
namespace GlobalTheory.Ker.CutAt
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem place_mul_eq_zero {D : D7} (V : HSp D) {g : GA D V} (α : Af D.host.F)
    (h : (α ⊗ₜ[D.host.F] (1 : D.host.E) : AfE D) • ((finHom V g).1 - 1) = 0) (i j : Fin V.rank) :
    algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 α) * (mt V g - 1) i j = 0 := by
  have hfm : (finHom V g).1 = (mt V g).map (finPart D) := GlobalTheory.UnitarySplit.val_bc _ _
  have hal : algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 α) =
      (pairA D.host.F 0 α) ⊗ₜ[D.host.F] (1 : D.host.E) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  apply GlobalTheory.UnitarySplit.parts_inj D
  · rw [map_mul, map_zero]
    have : infPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 α)) = 0 := by
      rw [hal]; exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (TensorProduct.zero_tmul _ _)
    rw [this, zero_mul]
  · rw [map_mul, map_zero]
    have h1 : finPart D (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 α)) = α ⊗ₜ[D.host.F] (1 : D.host.E) := by
      rw [hal]; exact Algebra.TensorProduct.map_tmul _ _ _ _
    have h2 : finPart D ((mt V g - 1) i j) = ((finHom V g).1 - 1) i j := by
      rw [hfm, Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, map_sub, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [h1, h2]
    have := congrFun (congrFun h i) j
    simpa [Matrix.smul_apply] using this
end GlobalTheory.Ker.CutAt
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.Member.RatElt
theorem bc_map_incl {F E : Type} [Field F] [Field E] [Algebra F E] {R S : Type} [CommRing R] [Algebra F R]
    [CommRing S] [Algebra F S] (φ : R →ₐ[F] S) {n : ℕ} (g : GL (Fin n) E) :
    (Formalism.UG.bc (Algebra.TensorProduct.map φ (AlgHom.id F E)).toRingHom (Formalism.UG.bc (inclR (F := F) R) g)).1 =
      (g : Matrix (Fin n) (Fin n) E).map (inclR (F := F) S) := by
  ext i j
  simp [Formalism.UG.bc, inclR]
end GlobalTheory.Member.RatElt
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.Member.RatElt
variable {D : D7}
theorem fin_eq {V : HSp D} {γ : GA D V} {γ' : GL (Fin V.rank) D.host.E} (h : IsRat V γ γ') :
    (finHom V γ).1 = (γ' : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map (inclR (F := D.host.F) (Af D.host.F)) := by
  unfold finHom IsRat at *
  rw [MonoidHom.comp_apply, h]
  exact bc_map_incl _ _
end GlobalTheory.Member.RatElt
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory.Member
namespace GlobalTheory.UnRep.Space
theorem finrank_two (D : D7) : Module.finrank D.host.F D.host.E = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield D.host.E) D.host.E
end GlobalTheory.UnRep.Space
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory.Member
namespace GlobalTheory.UnRep.Space
theorem herm_neg_eq {D : D7} (V : HSp D) (u v : Fin V.rank → D.host.E) :
    herm (-V.gramᵀ) u v = -GlobalTheory.UnRep.hermE (cF D) V.gramᵀ u v := by
  unfold herm GlobalTheory.UnRep.hermE
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  change u a * (-V.gram b a) * cc (v b) = -(u a * V.gram b a * cc (v b))
  ring
end GlobalTheory.UnRep.Space
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.Member.RatElt
theorem hform_eq {A : Type} [CommRing A] {n : ℕ} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A) (x y : Fin n → A) :
    Formalism.UG.hform σ J x y = (σ ∘ x) ⬝ᵥ (J *ᵥ y) := by
  simp [Formalism.UG.hform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
end GlobalTheory.Member.RatElt
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.Member.RatElt
theorem hform_mulVec {A : Type} [CommRing A] {n : ℕ} (σ : A →+* A) (J g : Matrix (Fin n) (Fin n) A)
    (x y : Fin n → A) :
    Formalism.UG.hform σ J (g *ᵥ x) (g *ᵥ y) = Formalism.UG.hform σ (Formalism.UG.cT σ g * J * g) x y := by
  have h : σ ∘ (g *ᵥ x) = (g.map σ) *ᵥ (σ ∘ x) := by
    funext i; exact RingHom.map_mulVec σ g x i
  rw [hform_eq, hform_eq, h, Formalism.UG.cT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec (σ ∘ x) (g.map σ)ᵀ, Matrix.vecMul_transpose]
end GlobalTheory.Member.RatElt
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.Member.RatElt
theorem hform_single {A : Type} [CommRing A] {n : ℕ} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    Formalism.UG.hform σ J (Pi.single i 1) (Pi.single j 1) = J i j := by
  have h : σ ∘ (Pi.single i 1 : Fin n → A) = Pi.single i 1 := by
    funext k; by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  rw [hform_eq, h]; simp
end GlobalTheory.Member.RatElt
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.Member.RatElt
theorem mem_UJ_iff {A : Type} [CommRing A] {n : ℕ} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A)
    (g : GL (Fin n) A) :
    g ∈ Formalism.UG.UJ σ J ↔ ∀ x y, Formalism.UG.hform σ J ((g : Matrix (Fin n) (Fin n) A) *ᵥ x)
      ((g : Matrix (Fin n) (Fin n) A) *ᵥ y) = Formalism.UG.hform σ J x y := by
  change Formalism.UG.cT σ (g : Matrix (Fin n) (Fin n) A) * J * (g : Matrix (Fin n) (Fin n) A) = J ↔ _
  constructor
  · intro h x y; rw [hform_mulVec, h]
  · intro h; ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rwa [hform_mulVec, hform_single, hform_single] at this
end GlobalTheory.Member.RatElt
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.UnitarySplit
variable {D : D7}
theorem hermA_eq (V : HSp D) (x y : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) :
    GlobalTheory.AdLat.hermA (cF D) V.gramᵀ x y =
      Formalism.UG.hform (sigR (Af D.host.F) D.sp.cm.sig) (JR (Af D.host.F) V.gram) y x := by
  unfold GlobalTheory.AdLat.hermA Formalism.UG.hform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change x b * (JR (Af D.host.F) V.gram a b) * sigR (Af D.host.F) D.sp.cm.sig (y a) = _
  ring
end GlobalTheory.UnitarySplit
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory.Member
namespace GlobalTheory.UnRep.Space
theorem isUnA_finHom {D : D7} (V : HSp D) (g : GA D V) : GlobalTheory.UnRep.IsUnA (cF D) V.gramᵀ (finHom V g).1 := by
  intro x y
  rw [GlobalTheory.UnitarySplit.hermA_eq, GlobalTheory.UnitarySplit.hermA_eq]
  exact (GlobalTheory.Member.RatElt.mem_UJ_iff _ _ _).1 (GlobalTheory.UnitarySplit.finHom_mem V g) y x
end GlobalTheory.UnRep.Space
end
section
namespace GlobalTheory.Ker.CutAt
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem exists_rat_real_trivAt_cong : ∀ (D : D7) (V : HSp D) (L : Lt D.host.E V.rank) (I : Ideal (𝓞 D.host.F)) (M : ℕ), (L.FG ∧ Submodule.span D.host.E (L : Set (Fin V.rank → D.host.E)) = ⊤) → I ≠ ⊥ → 0 < M → ∀ g : GA D V, ∃ γ ∈ GQ V, ∃ a ∈ GinfC V, ∃ g' ∈ GfC V, ∃ k ∈ GfC V, g = γ * a * g' * k ∧ TrivAt V I g' ∧ TrivOff V I k ∧ CongK V L M k ∧ ∀ J : Ideal (𝓞 D.host.E), (M : 𝓞 D.host.E) ∈ J → ∀ u ∈ hatV L, fmt V k *ᵥ u - u ∈ hatV (J • L) := by
  intro D V L I M ⟨hfg, hsp⟩ hI hM g
  obtain ⟨-, -, -, -, hcc, -, hc1, hGh, hdet, -, -⟩ := GlobalTheory.Member.latHat_eq_hat_and_gram D V
  have hG : GlobalTheory.UnRep.IsHermForm (GlobalTheory.Member.cF D) V.gramᵀ := ⟨hcc, hc1, hGh, hdet⟩
  obtain ⟨γ', h', k', e, hγ', hh', hk', heq, he1, he0, hh'e, hk'e, hk'c, hk'i⟩ :=
    exists_cut (GlobalTheory.Member.cF D) V.gramᵀ hG (GlobalTheory.UnRep.Space.finrank_two D) L hfg hsp I hI M hM (finHom V g)
      (GlobalTheory.UnRep.Space.isUnA_finHom V g)
  obtain ⟨hGQ, -, hrat, -, -⟩ := GlobalTheory.Member.RatElt.rational_elements D V
  obtain ⟨γ, hγ⟩ := hrat γ' (fun u v => by
    rw [GlobalTheory.UnRep.Space.herm_neg_eq V, GlobalTheory.UnRep.Space.herm_neg_eq V, hγ' u v])
  obtain ⟨-, -, -, hlift, -⟩ := GlobalTheory.UnitarySplit.real_finite_split D V
  obtain ⟨g₁, hg₁, hg₁f⟩ := hlift h' hh'
  obtain ⟨k₁, hk₁, hk₁f⟩ := hlift k' hk'
  have hfm : ∀ x : GA D V, (finHom V x).1 = (mt V x).map (finPart D) := fun x => GlobalTheory.UnitarySplit.val_bc _ _
  have hγfin : (finHom V γ).1 = GlobalTheory.UnRep.fm D.host.F γ'.1 := by
    rw [GlobalTheory.Member.RatElt.fin_eq hγ]
    rfl
  have hgu : finHom V g = finHom V γ * h' * k' :=
    Units.ext (by rw [Units.val_mul, Units.val_mul, heq, hγfin])
  have ha : γ⁻¹ * g * (g₁ * k₁)⁻¹ ∈ GinfC V := by
    rw [GinfC, MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, map_mul, hg₁f, hk₁f, hgu]
    group
  have hfk : fmt V k₁ = k'.1 := by rw [fmt, ← hfm, hk₁f]
  have hhat : ∀ S : Lt D.host.E V.rank, hatV S = GlobalTheory.AdLat.hat D.host.F (S : Set (Fin V.rank → D.host.E)) :=
    fun S => rfl
  refine ⟨γ, (hGQ γ).2 ⟨γ', hγ⟩, γ⁻¹ * g * (g₁ * k₁)⁻¹, ha, g₁, hg₁, k₁, hk₁, by group, ?_, ?_, ?_, ?_⟩
  · intro v hv ε ⟨α, hε, _, hα0⟩ i j
    rw [hε]
    apply place_mul_eq_zero V α _ i j
    rw [hg₁f]
    have hαe : α * e = α := by
      ext v'
      by_cases hvv : v' = v
      · rw [hvv]; simp [he1 v hv]
      · have : α v' = 0 := hα0 v' hvv
        simp [this]
    have ht : (α * e) ⊗ₜ[D.host.F] (1 : D.host.E) = (α ⊗ₜ[D.host.F] (1 : D.host.E)) * (e ⊗ₜ[D.host.F] (1 : D.host.E)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [← hαe, ht, ← smul_smul, hh'e, smul_zero]
  · intro v hv ε ⟨α, hε, _, hα0⟩ i j
    rw [hε]
    apply place_mul_eq_zero V α _ i j
    rw [hk₁f]
    have hαe : α * e = 0 := by
      ext v'
      by_cases hvv : v' = v
      · rw [hvv]; simp [he0 v hv]
      · have : α v' = 0 := hα0 v' hvv
        simp [this]
    rw [← hk'e, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hαe, TensorProduct.zero_tmul, zero_smul]
  · refine ⟨fun u => ?_, fun u hu => ?_⟩
    · rw [hfk, hhat]
      constructor
      · intro hu
        refine ⟨(k'⁻¹).1 *ᵥ u, hk'i u hu, ?_⟩
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      · rintro ⟨u₀, hu₀, rfl⟩
        obtain ⟨w, hw, hkw⟩ := hk'c u₀ hu₀
        have : k'.1 *ᵥ u₀ = u₀ + M • w := by rw [← hkw]; abel
        rw [this]
        exact AddSubgroup.add_mem _ hu₀ (AddSubgroup.nsmul_mem _ hw _)
    · rw [hhat] at hu
      rw [hfk]
      obtain ⟨w, hw, hkw⟩ := hk'c u hu
      exact ⟨w, hw, hkw⟩
  · intro J hJ u hu
    rw [hhat] at hu
    obtain ⟨w, hw, hkw⟩ := hk'c u hu
    rw [hfk, hkw, hhat]
    exact nsmul_mem_hat (F := D.host.F) L M J hJ hw
end GlobalTheory.Ker.CutAt
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_rational_real_trivialAt_congruent_factor : ∀ (D : D7) (V : HSp D) (L : Lt D.host.E V.rank) (I : Ideal (𝓞 D.host.F)) (M : ℕ), (L.FG ∧ Submodule.span D.host.E (L : Set (Fin V.rank → D.host.E)) = ⊤) → I ≠ ⊥ → 0 < M → ∀ g : GA D V, ∃ γ ∈ GQ V, ∃ a ∈ GinfC V, ∃ g' ∈ GfC V, ∃ k ∈ GfC V, g = γ * a * g' * k ∧ TrivAt V I g' ∧ TrivOff V I k ∧ CongK V L M k ∧ ∀ J : Ideal (𝓞 D.host.E), (M : 𝓞 D.host.E) ∈ J → ∀ u ∈ hatV L, fmt V k *ᵥ u - u ∈ hatV (J • L) := by
  first | exact @GlobalTheory.Ker.CutAt.exists_rat_real_trivAt_cong | exact GlobalTheory.Ker.CutAt.exists_rat_real_trivAt_cong | (intros; apply GlobalTheory.Ker.CutAt.exists_rat_real_trivAt_cong <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker.ExtInv
theorem eq_of_invariant : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (Lv : SW.Level C.X) (M : ℕ), 0 < M → (M : 𝓞 D.host.E) ∈ Lv.𝔪 → ∀ gL : Lt D.host.E T.rank → GA D T, (∀ L ∈ Lv.lats, gL L ∈ GfC T ∧ TrivAt T (C.under Lv) (gL L) ∧ IsMov (fmt T (gL L)) C.X.Λ L) → ∀ φ ψ : GA D T → ℂ, (∀ γ ∈ GQ T, ∀ g, φ (γ * g) = φ g) → (∀ γ ∈ GQ T, ∀ g, ψ (γ * g) = ψ g) → (∀ k, C.LevK Lv k 1 → ∀ g, φ (g * k) = φ g) → (∀ k, C.LevK Lv k 1 → ∀ g, ψ (g * k) = ψ g) → (∀ L ∈ Lv.lats, ∀ a ∈ GinfC T, φ (gL L * a) = ψ (gL L * a)) → φ = ψ := by
  intro D S T C Lv M hM hM𝔪 gL hgL φ ψ hφ hψ hφk hψk hag
  have hΛ : C.X.Λ.FG ∧ Submodule.span D.host.E (C.X.Λ : Set (Fin T.rank → D.host.E)) = ⊤ :=
    ⟨C.X.Λ_fg, C.X.Λ_span⟩
  have hm1 : IsMov (fmt T 1) C.X.Λ C.X.Λ := by rw [Red.fmt_one]; exact Red.isMov_one _
  obtain ⟨-, hL⟩ := GlobalTheory.T.self_dual_lattices_at_level D S T C
  have hI : C.under Lv ≠ ⊥ := (hL Lv 1 _ hΛ.1 hm1).2.2.1
  have hgrp := ((GlobalTheory.T.rational_unitary_group_structure D S T C).2.2.2 T).2.1
  have hcomm := ((GlobalTheory.T.rational_unitary_group_structure D S T C).2.2.2 T).2.2.2.1
  funext g
  obtain ⟨γ, hγ, a, ha, g', hg', k, hk, hg, ht, -, hck, hcJ⟩ := GlobalTheory.T.exists_rational_real_trivialAt_congruent_factor D T C.X.Λ (C.under Lv) M hΛ hI hM g
  have hinv : fmt T g' * fmt T g'⁻¹ = 1 := by rw [← (hgrp g' g'⁻¹).2.1, mul_inv_cancel, Red.fmt_one]
  obtain ⟨L, hLf, hLm⟩ := ((GlobalTheory.T.finiteAdelicLatticeTransport_laws D _ C.X.Λ hΛ).2.2.2 _ _ hinv).1
  have hLl : L ∈ Lv.lats := (hL Lv g' L hLf.1 hLm).2.1 ht
  obtain ⟨h1, h2, h3⟩ := hgL L hLl
  have hk1 : C.LevK Lv k 1 := Red.levK_one C Lv k hk hck.1 (hcJ _ hM𝔪)
  have hk2 : C.LevK Lv ((gL L)⁻¹ * g') 1 := GlobalTheory.T.level_group_congruent_of_two_lattice_moves D S T C Lv (gL L) g' L h1 hg' h2 ht hLf.1 h3 hLm
  have e : g = γ * (gL L * a * ((gL L)⁻¹ * g') * k) := by
    rw [hg, ← (hcomm a ha).2.2 _ h1]
    group
  rw [e, hφ γ hγ, hψ γ hγ, hφk k hk1, hψk k hk1, hφk _ hk2, hψk _ hk2]
  exact hag L hLl a ha
end GlobalTheory.Ker.ExtInv
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (Lv : SW.Level C.X) (M : ℕ), 0 < M → (M : 𝓞 D.host.E) ∈ Lv.𝔪 → ∀ gL : Lt D.host.E T.rank → GA D T, (∀ L ∈ Lv.lats, gL L ∈ GfC T ∧ TrivAt T (C.under Lv) (gL L) ∧ IsMov (fmt T (gL L)) C.X.Λ L) → ∀ φ ψ : GA D T → ℂ, (∀ γ ∈ GQ T, ∀ g, φ (γ * g) = φ g) → (∀ γ ∈ GQ T, ∀ g, ψ (γ * g) = ψ g) → (∀ k, C.LevK Lv k 1 → ∀ g, φ (g * k) = φ g) → (∀ k, C.LevK Lv k 1 → ∀ g, ψ (g * k) = ψ g) → (∀ L ∈ Lv.lats, ∀ a ∈ GinfC T, φ (gL L * a) = ψ (gL L * a)) → φ = ψ := by
  first | exact @GlobalTheory.Ker.ExtInv.eq_of_invariant | exact GlobalTheory.Ker.ExtInv.eq_of_invariant | (intros; apply GlobalTheory.Ker.ExtInv.eq_of_invariant <;> assumption)
