-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Equi.claim_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:58:37.696845+00:00
-- url     : https://prove2.me/submissions/862dfda6-7100-4a80-b012-114a0da4858a

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_2b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCosetScaledRiemannSumStatement
import Definitions.hex_34.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximationStatement
import Definitions.hex_13.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCongruenceRefinementStatement
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetEmptyPlacesLatticeStatement
import Definitions.hex_c0.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetUnitIdealIntegralStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Equidistribution
import Theorems.hex_00.hex_de.Thm_GlobalTheory_CompanionTheory_Equi_squeeze_of_approx
import Theorems.hex_d1.hex_4c.Thm_GlobalTheory_CompanionTheory_Equi_mul_pow_prime
import Theorems.hex_c7.hex_90.Thm_GlobalTheory_CompanionTheory_Equi_est
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_9d.hex_75.Thm_GlobalTheory_T_coset_congruence_refinement
import Theorems.hex_da.hex_7c.Thm_GlobalTheory_T_locally_constant_box_approximation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Equi
theorem _root_.solution {θ : ℝ →+* Ainf F} {li : Measure (Ainf F)} {lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)}
    (hlam : ∀ v, IsStdV v (lam v)) {ι : Type} [Fintype ι] {S : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ S) (hS : Claim θ li lam ι S) : Claim θ li lam ι (insert v S) := by
  intro I hI hcop x0 φ ψ hφ hφc hψ
  have hcopS : ∀ w ∈ S, ¬ I ≤ w.asIdeal := fun w hw => hcop w (Finset.mem_insert_of_mem hw)
  have hcopv : ¬ I ≤ v.asIdeal := hcop v (Finset.mem_insert_self _ _)
  have hψS : ∀ w ∈ S, Continuous (ψ w) ∧ HasCompactSupport (ψ w) := fun w hw => hψ w (Finset.mem_insert_of_mem hw)
  obtain ⟨hψc, hψs⟩ := hψ v (Finset.mem_insert_self _ _)
  have hφa : Continuous fun y => |φ y| := hφ.abs
  have hφca : HasCompactSupport fun y => |φ y| := hφc.comp_left (g := fun t : ℝ => |t|) abs_zero
  have hψa : ∀ w ∈ S, Continuous (fun y => |ψ w y|) ∧ HasCompactSupport (fun y => |ψ w y|) := fun w hw =>
    ⟨(hψS w hw).1.abs, (hψS w hw).2.comp_left (g := fun t : ℝ => |t|) abs_zero⟩
  obtain ⟨B, hB0, hB⟩ := GlobalTheory.T.locally_constant_box_approximation F v (lam v) (hlam v) ι (ψ v) hψc hψs
  have hcell : ∀ (k : ℕ) (c : ι → Fv F v), ∃ x1 : ι → F, ∀ x : ι → F,
      (x ∈ cosetOff (insert v S) I x0 ∧ ∀ i, algebraMap F (Fv F v) (x i) - c i ∈ ballV v k) ↔
        x ∈ cosetOff S (I * v.asIdeal ^ k) x1 := fun k c => GlobalTheory.T.coset_congruence_refinement F ι S v hv I hI hcopv k x0 c
  choose x1 hx1 using hcell
  have hJ := fun k => mul_pow_prime hv hI hcopS k
  have hP := fun (k : ℕ) (c : ι → Fv F v) => hS _ (hJ k).1 (hJ k).2 (x1 k c) φ ψ hφ hφc hψS
  have hQ := fun (k : ℕ) (c : ι → Fv F v) => hS _ (hJ k).1 (hJ k).2 (x1 k c) (fun y => |φ y|) (fun w y => |ψ w y|) hφa hφca hψa
  have hest := fun (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) (C : Finset (ι → Fv F v))
      (hap : ∀ y, |ψ v y - ∑ c ∈ C, ψ v c * boxInd v k c y| ≤ δ * ∑ c ∈ C, boxInd v k c y) (ε : ℝ) (hε : 0 < ε) =>
    est θ hv φ ψ ε δ hδ C (fun c => cosetOff S (I * v.asIdeal ^ k) (x1 k c)) (fun c _ => hx1 k c) hap
      (fun c _ => (hP k c).1 ε hε) (fun c _ => (hQ k c).1 ε hε)
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain ⟨k, C, h1, -, -⟩ := hB 1 one_pos
    exact (hest 1 zero_le_one k C h1 ε hε).1
  set N := Fintype.card ι
  set D := Module.finrank ℚ F * N
  set Nf : ℝ := ((Ideal.absNorm I : ℝ) ^ N)⁻¹ with hNf
  have hNf0 : 0 ≤ Nf := by positivity
  set M : ℝ := (∫ y, φ y ∂(Measure.pi fun _ => li)) * ∏ w ∈ S, ∫ y, ψ w y ∂(Measure.pi fun _ => lam w) with hM
  set M' : ℝ := (∫ y, |φ y| ∂(Measure.pi fun _ => li)) * ∏ w ∈ S, ∫ y, |ψ w y| ∂(Measure.pi fun _ => lam w) with hM'
  have hM'0 : 0 ≤ M' := mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
  have hnorm : ∀ k : ℕ, ((Ideal.absNorm (I * v.asIdeal ^ k) : ℝ) ^ N)⁻¹ =
      Nf * (((Ideal.absNorm v.asIdeal : ℝ) ^ k) ^ N)⁻¹ := fun k => by
    rw [map_mul, map_pow, hNf]
    push_cast
    rw [mul_pow, mul_inv]
  have htarget : ((Ideal.absNorm I : ℝ) ^ N)⁻¹ * ((∫ y, φ y ∂(Measure.pi fun _ => li)) *
      ∏ w ∈ insert v S, ∫ y, ψ w y ∂(Measure.pi fun _ => lam w)) =
      Nf * M * ∫ y, ψ v y ∂(Measure.pi fun _ => lam v) := by
    rw [Finset.prod_insert hv, hM]
    ring
  rw [htarget]
  refine squeeze_of_approx (K := Nf * M' * B + Nf * |M| * B) (by positivity) fun δ hδ => ?_
  obtain ⟨k, C, h1, h2, h3⟩ := hB δ hδ
  set q : ℝ := (((Ideal.absNorm v.asIdeal : ℝ) ^ k) ^ N)⁻¹ with hq
  refine ⟨fun ε => ∑ c ∈ C, ψ v c * (ε ^ D * ∑' x : cosetOff S (I * v.asIdeal ^ k) (x1 k c), term θ S φ ψ ε x.1),
    fun ε => ∑ c ∈ C, ε ^ D * ∑' x : cosetOff S (I * v.asIdeal ^ k) (x1 k c),
      term θ S (fun y => |φ y|) (fun w y => |ψ w y|) ε x.1,
    ∑ c ∈ C, ψ v c * (Nf * q * M), ∑ c ∈ C, Nf * q * M', ?_, ?_, ?_, ?_, ?_⟩
  · refine tendsto_finset_sum _ fun c _ => Tendsto.const_mul _ ?_
    have := (hP k c).2
    rwa [hnorm] at this
  · refine tendsto_finset_sum _ fun c _ => ?_
    have := (hQ k c).2
    rwa [hnorm] at this
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have h4 := (hest δ hδ.le k C h1 ε hε0).2
    have hp : 0 ≤ ε ^ D := by positivity
    have e1 : ε ^ D * (∑' x : cosetOff (insert v S) I x0, term θ (insert v S) φ ψ ε x.1) -
        ∑ c ∈ C, ψ v c * (ε ^ D * ∑' x : cosetOff S (I * v.asIdeal ^ k) (x1 k c), term θ S φ ψ ε x.1) =
        ε ^ D * ((∑' x : cosetOff (insert v S) I x0, term θ (insert v S) φ ψ ε x.1) -
          ∑ c ∈ C, ψ v c * ∑' x : cosetOff S (I * v.asIdeal ^ k) (x1 k c), term θ S φ ψ ε x.1) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e1, abs_mul, abs_of_nonneg hp, ← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h4 hp
  · have e1 : ∑ c ∈ C, ψ v c * (Nf * q * M) = Nf * M * ∑ c ∈ C, ψ v c * q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e1, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hNf0, abs_sub_comm]
    calc Nf * |M| * _ ≤ Nf * |M| * (δ * B) := by gcongr
      _ ≤ δ * (Nf * M' * B + Nf * |M| * B) := by
        have : 0 ≤ δ * (Nf * M' * B) := by positivity
        nlinarith
  · rw [Finset.sum_const, nsmul_eq_mul]
    have e1 : (C.card : ℝ) * (Nf * q * M') = Nf * M' * ((C.card : ℝ) * q) := by ring
    rw [e1]
    have h5 : Nf * M' * ((C.card : ℝ) * q) ≤ Nf * M' * B := by gcongr
    have h6 : 0 ≤ Nf * |M| * B := by positivity
    linarith
end GlobalTheory.CompanionTheory.Equi
