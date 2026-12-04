-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.induced_lattice_map_sz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:16.416957+00:00
-- url     : https://prove2.me/submissions/b852ec1f-6257-441a-aaf9-f5e8f10e4213

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Theorems.hex_ba.hex_18.Thm_Formalism_L2_Col_T2_kronMap_apply
import Theorems.hex_75.hex_e4.Thm_Formalism_L2_Col_T2_kron_szVec_mem
import Theorems.hex_bb.hex_ef.Thm_Formalism_L2_Col_T2_kron_szVec_pt
import Theorems.hex_05.hex_8a.Thm_Formalism_L2_Col_T2_range_kron_szVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (B Wh : HLat K) (Ψ : ((∀ i, G i) → Wh.V) →ₗ[K] B.V) (hΨ : Function.Injective Ψ)
    (hL : B.L = (T2.piL (∀ i, G i) Wh.L).map (Ψ.restrictScalars (𝓞 K)))
    (U : Submodule K B.V) (hU : U = (RamFun.ramFun K G Wh.V).map Ψ) :
    (T2.piL (T2.SzIdx G) Wh.L).map ((Ψ ∘ₗ T2.kronMap K Wh.V (T2.szVec G)).restrictScalars (𝓞 K)) =
      B.L ⊓ U.restrictScalars (𝓞 K) := by
  haveI : FiniteDimensional K Wh.V := Module.Finite.of_basis Wh.b
  ext x
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hL]
      refine ⟨T2.kronMap K Wh.V (T2.szVec G) F, fun a _ => ?_, rfl⟩
      rw [T2.kronMap_apply]
      exact Submodule.sum_mem _ fun c _ => zsmul_mem (hF c (Set.mem_univ c)) _
    · show Ψ (T2.kronMap K Wh.V (T2.szVec G) F) ∈ U
      rw [hU]
      exact Submodule.mem_map_of_mem (T2.kron_szVec_mem G F)
  · rintro ⟨hx, hxU⟩
    rw [hL] at hx
    obtain ⟨F0, hF0, rfl⟩ := hx
    have hxU' : Ψ F0 ∈ U := hxU
    rw [hU] at hxU'
    obtain ⟨F1, hF1, he⟩ := hxU'
    have h01 : F1 = F0 := hΨ he
    subst h01
    rw [← T2.range_kron_szVec] at hF1
    obtain ⟨F, hF⟩ := hF1
    refine ⟨F, fun c _ => ?_, ?_⟩
    · rw [← T2.kron_szVec_pt (K := K) G F c, hF]
      exact hF0 _ (Set.mem_univ _)
    · show Ψ (T2.kronMap K Wh.V (T2.szVec G) F) = Ψ F1
      rw [hF]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
