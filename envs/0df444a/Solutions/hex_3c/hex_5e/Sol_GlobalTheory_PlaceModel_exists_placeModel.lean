-- Prove2me | solution 1 for GlobalTheory.PlaceModel.exists_placeModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:50:10.928154+00:00
-- url     : https://prove2.me/submissions/5a4961ae-1346-43bf-9fed-b6d27c407586

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_57.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LinearIndependentWave
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Theorems.hex_35.hex_2d.Thm_GlobalTheory_PlaceModel_isBichar_symplO
import Theorems.hex_be.hex_d8.Thm_GlobalTheory_PlaceModel_heisL_comm
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_64.hex_0b.Thm_GlobalTheory_PlaceModel_heisL_half
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_PlaceModel_inv_smul_nsmul
import Theorems.hex_a5.hex_ca.Thm_GlobalTheory_PlaceModel_half_div
import Theorems.hex_8f.hex_72.Thm_GlobalTheory_PlaceModel_halfInd_eq_ind
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_db.hex_70.Thm_GlobalTheory_DualPairCheck_gram_star
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_ce.hex_5d.Thm_GlobalTheory_DualPairCheck_trace_cA
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_LatVac_gram_star
import Theorems.hex_30.hex_a0.Thm_GlobalTheory_PlaceModel_exists_intertwiner
import Theorems.hex_21.hex_4d.Thm_GlobalTheory_WeilUnramifiedCompare_hT_coord
import Theorems.hex_4a.hex_69.Thm_GlobalTheory_WeilUnramifiedCompare_intAf_mul
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_WeilUnramifiedCompare_mem_hermitianStandardLattice_iff_pairing_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceModel
open GlobalTheory.DualPairCheck (cA_incA gram_star trace_cA star_purely_imaginary_eq_neg)
open GlobalTheory.WeilUnramifiedCompare (mem_hermitianStandardLattice_iff_pairing_integral hT_coord intAf_mul)
variable {D : D7} (S T : HSp D)
variable {S T} {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)}
  {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F}
namespace GlobalTheory.PlaceModel
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {e : AE D} (hec : e * cA D e = 0) (Λ : AddSubgroup (WO S T))
    (hLL' : ∀ u ∈ Λ ⊓ half S T e, ∀ y ∈ Λ ⊓ half S T (cA D e), ψ (symplO S T u y) = 1)
    (hX : ∀ x ∈ half S T e, (∀ y ∈ Λ ⊓ half S T (cA D e), ψ (symplO S T x y) = 1) → x ∈ Λ ⊓ half S T e)
    (hY : ∀ y ∈ half S T (cA D e), (∀ u ∈ Λ ⊓ half S T e, ψ (symplO S T u y) = 1) → y ∈ Λ ⊓ half S T (cA D e))
    (hfin : ∀ k : ℕ, 0 < k → ∃ R : Set (WO S T), R.Finite ∧
      ∀ t ∈ Λ ⊓ half S T e, ∃ r ∈ R, ∃ u ∈ Λ ⊓ half S T e, t = r + k • u)
    {c : ℂ} (hc : c ≠ 0) (f₀ : WO S T → ℂ) (hf : ∀ u ∈ Λ ⊓ half S T e, heisO ψ S T u f₀ = f₀)
    (hf' : ∀ u ∈ Λ ⊓ half S T (cA D e), heisO ψ S T u f₀ = f₀) :
    ∃ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) e Λ c f₀ Tm := by
  have tf : ∀ k : ℕ, 0 < k → Function.Injective fun t : WO S T => k • t := fun k hk a b hab => by
    rw [← inv_smul_nsmul S T hk a, ← inv_smul_nsmul S T hk b]
    exact congrArg _ hab
  have c1 : cA D e * e = 0 := by rw [mul_comm, hec]
  have c2 : cA D (cA D e) * cA D e = 0 := by rw [cA_cA, hec]
  obtain ⟨Tm, h0, h1⟩ := exists_intertwiner (X := half S T e) (Y := half S T (cA D e)) (L := Λ ⊓ half S T e)
    (L' := Λ ⊓ half S T (cA D e)) (isBichar_symplO S T ψ) inf_le_right inf_le_right hLL' hX hY
    (half_div S T e) (half_div S T _) tf hfin (heisL S T ψ) (heisL_half S T ψ c1) (heisL_half S T ψ c2)
    (fun x _ y _ => heisL_comm S T ψ x y) f₀ hf hf'
  have h2 := fun Φ (hΦ : IsSBHalf e Λ Φ) =>
    h1 Φ (fun t ht => (isHalf_iff S T).1 (hΦ.1 t ht)) _ hΦ.2.choose_spec.1
      (fun u hu => hΦ.2.choose_spec.2.1 u hu.1 ((isHalf_iff S T).2 hu.2))
      fun t ht => ⟨hΦ.2.choose_spec.2.2 t ht, (half S T e).nsmul_mem ((isHalf_iff S T).1 (hΦ.1 t ht)) _⟩
  refine ⟨c⁻¹ • Tm, fun Φ hΦ x hx => ?_, fun Φ hΦ y hy => ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, (h2 Φ hΦ).1 x ((isHalf_iff S T).1 hx)]
    exact ((heisL S T ψ x).map_smul _ _).symm
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, (h2 Φ hΦ).2 y ((isHalf_iff S T).1 hy)]
    exact ((heisL S T ψ y).map_smul _ _).symm
  · rw [LinearMap.smul_apply, LinearMap.map_smul, halfInd_eq_ind, h0, smul_smul, inv_mul_cancel₀ hc, one_smul]
end GlobalTheory.PlaceModel
