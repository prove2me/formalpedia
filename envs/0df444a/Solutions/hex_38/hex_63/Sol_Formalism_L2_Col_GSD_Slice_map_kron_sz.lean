-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Slice.map_kron_sz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:59:04.432342+00:00
-- url     : https://prove2.me/submissions/0f4aaaab-ca60-440a-8eef-fb2659590a89

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_ba.hex_18.Thm_Formalism_L2_Col_T2_kronMap_apply
import Theorems.hex_bb.hex_ef.Thm_Formalism_L2_Col_T2_kron_szVec_pt
import Theorems.hex_75.hex_e4.Thm_Formalism_L2_Col_T2_kron_szVec_mem
import Theorems.hex_05.hex_8a.Thm_Formalism_L2_Col_T2_range_kron_szVec
import Theorems.hex_77.hex_8d.Thm_Formalism_L2_Col_GSD_Slice_split_kron
import Theorems.hex_04.hex_04.Thm_Formalism_L2_Col_GSD_Slice_split_mem_intDel
import Theorems.hex_c1.hex_25.Thm_Formalism_L2_Col_GSD_finiteDimensional_EqFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
  {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] [MulAction (∀ i, G i) S.D] [SMulCommClass (∀ i, G i) S.G S.D]
namespace Formalism.L2.Col.GSD
namespace Slice
theorem _root_.solution (σ : S.Slice (∀ i, G i)) (h : S.Ok)
    (hN : ∀ (b : ∀ i, G i) (d : S.D), S.Del (b • d) = S.Del d) (U : Submodule K S.EqFun)
    (hU : U.map (σ.split : S.EqFun →ₗ[K] ((∀ i, G i) → (S.restr σ.T).EqFun)) =
      RamFun.ramFun K G (S.restr σ.T).EqFun) :
    (T2.piL (T2.SzIdx G) (S.restr σ.T).intDel).map ((σ.kron (T2.szVec G)).restrictScalars (𝓞 K)) =
      S.intDel ⊓ U.restrictScalars (𝓞 K) := by
  have : FiniteDimensional K (S.restr σ.T).EqFun := GSD.finiteDimensional_EqFun _ (S.restr_ok h σ.T)
  ext φ
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨?_, ?_⟩
    · show σ.kron (T2.szVec G) F ∈ S.intDel
      rw [σ.split_mem_intDel hN]
      intro b
      rw [σ.split_kron, T2.kronMap_apply]
      exact Submodule.sum_mem _ fun c _ => zsmul_mem (hF c (Set.mem_univ c)) _
    · show σ.kron (T2.szVec G) F ∈ U
      have h1 : σ.split (σ.kron (T2.szVec G) F) ∈ RamFun.ramFun K G (S.restr σ.T).EqFun := by
        rw [σ.split_kron]
        exact T2.kron_szVec_mem G F
      rw [← hU] at h1
      obtain ⟨φ', hφ', he⟩ := h1
      rw [← σ.split.injective he]
      exact hφ'
  · rintro ⟨hφ, hφU⟩
    have h1 : σ.split φ ∈ RamFun.ramFun K G (S.restr σ.T).EqFun := by
      rw [← hU]
      exact Submodule.mem_map_of_mem hφU
    rw [← T2.range_kron_szVec] at h1
    obtain ⟨F, hF⟩ := h1
    refine ⟨F, fun c _ => ?_, ?_⟩
    · rw [← T2.kron_szVec_pt (K := K) G F c, hF]
      exact (σ.split_mem_intDel hN φ).1 hφ _
    · show σ.kron (T2.szVec G) F = φ
      unfold Slice.kron
      rw [LinearMap.comp_apply, hF]
      exact σ.split.symm_apply_apply φ
end Slice
end Formalism.L2.Col.GSD
