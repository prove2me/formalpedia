-- Prove2me | solution 2 for GlobalTheory.Mem.ReadEx.exists_reads_tup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:49.951463+00:00
-- url     : https://prove2.me/submissions/40d80166-3c1c-4a8d-b6db-25084c61b45b

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_Mem_ReadEx_toIdl_finAf
import Theorems.hex_9e.hex_98.Thm_GlobalTheory_Mem_ReadEx_finAf_diag
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_Mem_ReadEx_exists_reads
import Theorems.hex_36.hex_46.Thm_GlobalTheory_Mem_ReadEx_map_finPartI
import Theorems.hex_9d.hex_ab.Thm_GlobalTheory_Mem_ReadEx_exists_read
import Theorems.hex_0e.hex_77.Thm_GlobalTheory_Mem_ReadEx_ker_of_reads
import Theorems.hex_e6.hex_b9.Thm_GlobalTheory_Mem_ReadEx_exists_congN
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_Mem_ReadEx_map_wildAt
import Theorems.hex_fa.hex_00.Thm_GlobalTheory_Mem_ReadEx_map_inertAt
import Theorems.hex_ea.hex_76.Thm_GlobalTheory_Mem_ReadEx_map_idF
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_8d.hex_d1.Thm_GlobalTheory_Mem_GoodPlace_goodPl_under_iff
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.L2.DIV (AfE RInt congN congU intU suppAt inertAt wildAt ratId idF GoodPl)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.ReadEx
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (K : Type) [Field K] (σ : K →+* ℂ) (S : Set ℕ), (∀ μ : Formalism.L2.DIV.Tup H.F H.E K S, ∃ ξ : HChar H.E, Reads σ (μ.1 : Formalism.L2.DIV.Chr H.F H.E K) ξ) ∧ ∀ ξ : HChar H.E, IsTwist H S ξ → (∀ a, ((ξ.1 a : ℂˣ) : ℂ) ∈ σ.range) → ∃ μ : Formalism.L2.DIV.Tup H.F H.E K S, Reads σ (μ.1 : Formalism.L2.DIV.Chr H.F H.E K) ξ := by
  intro R H K _ σ S
  refine ⟨fun μ => exists_reads σ μ.1 μ.2.1.1.1.1.1 μ.2.1.1.1.1.2, ?_⟩
  rintro ξ ⟨⟨n, hn, hord⟩, hF, ht, hr⟩ hσ
  obtain ⟨c, -, hcm, -⟩ := HostCM.host_cm R H
  have := hcm.cplx
  have hfin := map_finPartI hn hord
  obtain ⟨μ, hμ⟩ := exists_read (F := H.F) σ ξ hfin hσ
  refine ⟨⟨μ, ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩, hμ⟩
  · rintro _ ⟨k, rfl⟩
    refine ker_of_reads hμ ?_
    rw [← finAf_diag, toIdl_finAf, hfin]
    exact ξ.2.2 k
  · obtain ⟨N, hN, h⟩ := exists_congN (F := H.F) ht
    exact ⟨N, hN, fun y hy => ker_of_reads hμ (h y hy)⟩
  · refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, MonoidHom.ext fun y => ?_⟩
    have h1 : y ^ n ∈ μ.ker := ker_of_reads hμ (by
      rw [map_pow, map_pow]
      exact congrArg (fun χ : HChar H.E => χ.1 (toIdl H.F H.E y)) hord)
    rw [MonoidHom.mem_ker, map_pow] at h1
    exact h1
  · rintro _ ⟨b, rfl⟩
    exact ker_of_reads hμ (map_idF ht hF b)
  · exact Subgroup.mem_iInf.2 fun v y hy => ker_of_reads hμ (map_wildAt ht hy)
  · refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv y hy =>
      ker_of_reads hμ (map_inertAt ht (fun P hP => by_contra fun hn => hv ?_) hy)
    subst hP
    exact (GoodPlace.goodPl_under_iff R H S P).2 (hr P hn)
end GlobalTheory.Mem.ReadEx
