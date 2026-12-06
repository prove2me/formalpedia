-- Prove2me | solution 1 for GlobalTheory.DetInv.PadicInclusionHoms.iSup_eig_eq_top_of_isSplitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:56:47.753962+00:00
-- url     : https://prove2.me/submissions/f43b6d0c-cbd2-417d-821c-b723e408ef6c

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInter
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExact
import Definitions.hex_3a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPoint
import Theorems.hex_3e.hex_d4.Thm_GlobalTheory_DetInv_PadicInclusionHoms_exists_hom_padicIncl
import Theorems.hex_7c.hex_b3.Thm_GlobalTheory_DetInv_PadicInclusionHoms_mem_eig_iff_padicIncl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PadicInclusionHoms
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ]
namespace GlobalTheory.DetInv.PadicInclusionHoms
theorem _root_.solution {C : Type} [Field C] [Algebra O C] {h : ℕ}
    (ρ : ℤ_[p] ⊗[ℤ] Λ →+* Matrix (Fin h) (Fin h) O)
    (hρ : ∀ r, ρ (algebraMap ℤ_[p] _ r) = padicToO p O r • (1 : Matrix (Fin h) (Fin h) O))
    {J : Type} [Finite J] {τ : J → Λ →+* O} (hτ : EigenSplit.IsSplitting (embC C τ)) :
    (⨆ σ : ℤ_[p] ⊗[ℤ] Λ →+* O, eig C ρ σ) = ⊤ := by
  classical
  have := Fintype.ofFinite J
  let ρ' : Λ →+* Module.End C (Fin h → C) :=
    (Matrix.toLinAlgEquiv' (R := C) (n := Fin h)).toRingEquiv.toRingHom.comp
      ((algebraMap O C).mapMatrix.comp (ρ.comp (padicIncl p Λ)))
  rw [eq_top_iff]
  intro x _
  rw [← EigenSplit.sum_proj hτ ρ' x]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨σ, hσ⟩ := exists_hom_padicIncl (p := p) (τ i)
  refine Submodule.mem_iSup_of_mem σ ((mem_eig_iff_padicIncl ρ hρ σ _).2 fun a => ?_)
  have h1 := EigenSplit.mem_eigenSub.1 (EigenSplit.proj_mem hτ ρ' i x) a
  have h2 : σ (padicIncl p Λ a) = τ i a := RingHom.congr_fun hσ a
  rw [h2]
  exact h1
end GlobalTheory.DetInv.PadicInclusionHoms
