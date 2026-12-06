-- Prove2me | solution 2 for GlobalTheory.LvT.Built.ValLat.mem_closure_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:44:41.023557+00:00
-- url     : https://prove2.me/submissions/3499beda-a9b8-480c-8116-b98bce4d6f96

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Theorems.hex_89.hex_0d.Thm_GlobalTheory_LvT_Built_ValLat_map_ten_int
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_DIV_lc_mem_locP
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_37.hex_45.Thm_GlobalTheory_JetOpWeylLat_delStd_le_span
import Theorems.hex_24.hex_82.Thm_GlobalTheory_JetOpWeylLat_smul_mem_localizationAt_of_valuation
import Theorems.hex_81.hex_82.Thm_GlobalTheory_JetOpWeylLat_ten_mem_delStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {n : ℕ}
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution (σ : K →+* ℂ) (w : HeightOneSpectrum (𝓞 K)) (O : Subring K) (hO : ∀ x, x ∈ O ↔ w.valuation K x ≤ 1)
    (lam : ι → DomWeight n) (z : Pol ℂ ι n) :
    z ∈ AddSubgroup.closure {p | ∃ (r : K) (f : ι → MvPolynomial (Fin n × Fin n) ℤ), r ∈ O ∧ (∀ τ, f τ ∈ delSq ℤ n (lam τ)) ∧
      p = σ r • Formalism.MainNotions.product_first_zeroth_parts.ten (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ))} ↔
    ∃ z₀ ∈ localization₂ w.asIdeal (delStd K lam), z = MvPolynomial.map σ z₀ := by
  constructor
  · intro hz
    induction hz using AddSubgroup.closure_induction with
    | mem q hq =>
      obtain ⟨r, f, hr, hf, rfl⟩ := hq
      have h0 := GlobalTheory.JetOpWeylLat.ten_mem_delStd (K := K) lam hf
      have h1 := GlobalTheory.JetOpWeylLat.smul_mem_localizationAt_of_valuation w ((hO r).1 hr) h0
      refine ⟨_, h1, ?_⟩
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ten_int]
    | zero => exact ⟨0, Submodule.zero_mem _, (map_zero (MvPolynomial.map σ)).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      exact ⟨a + b, Submodule.add_mem _ ha hb, (map_add (MvPolynomial.map σ) _ _).symm⟩
    | neg a _ ha =>
      obtain ⟨a, ha, rfl⟩ := ha
      exact ⟨-a, Submodule.neg_mem _ ha, (map_neg (MvPolynomial.map σ) _).symm⟩
  · rintro ⟨z₀, hz, rfl⟩
    generalize hS : (AddSubgroup.closure _ : AddSubgroup (Pol ℂ ι n)) = S
    have key : ∀ y ∈ delStd K lam, ∀ r ∈ O, MvPolynomial.map σ (r • y) ∈ S := by
      intro y hy
      have hy' := GlobalTheory.JetOpWeylLat.delStd_le_span lam hy
      clear hy
      induction hy' using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨f, hf, rfl⟩ := hq
        intro r hr
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_ten_int, ← MvPolynomial.smul_eq_C_mul, ← hS]
        exact AddSubgroup.subset_closure ⟨r, f, hr, hf, rfl⟩
      | zero => intro r _; rw [smul_zero, map_zero]; exact S.zero_mem
      | add a b _ _ ha hb => intro r hr; rw [smul_add, map_add]; exact S.add_mem (ha r hr) (hb r hr)
      | smul c a _ ha =>
        intro r hr
        rw [← algebraMap_smul K c a, smul_smul]
        exact ha _ (O.mul_mem hr ((hO _).2 (w.valuation_le_one c)))
    obtain ⟨s, hs, hz⟩ := (lc_mem_locP w _ _).1 hz
    have hv : w.valuation K (algebraMap (𝓞 K) K s) = 1 := (w.valuation_eq_one_iff_notMem).2 hs
    have hs0 : algebraMap (𝓞 K) K s ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv
      exact zero_ne_one hv
    have := key _ hz (algebraMap (𝓞 K) K s)⁻¹ ((hO _).2 (by rw [map_inv₀, hv, inv_one]))
    rwa [← algebraMap_smul K s z₀, smul_smul, inv_mul_cancel₀ hs0, one_smul] at this
end GlobalTheory.LvT.Built.ValLat
