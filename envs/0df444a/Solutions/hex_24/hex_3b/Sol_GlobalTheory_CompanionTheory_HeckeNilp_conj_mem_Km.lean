-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeNilp.conj_mem_Km
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:28:23.913334+00:00
-- url     : https://prove2.me/submissions/1b39b175-0d3d-49de-b895-0aab1f719851

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_90.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorsCommuteOnFixed
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsOpenOhat
import Definitions.hex_a1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenLeft
import Theorems.hex_0f.hex_25.Thm_GlobalTheory_CompanionTheory_HeckeNilp_mem_Km_of_entries
import Theorems.hex_88.hex_d3.Thm_GlobalTheory_CompanionTheory_HeckeNilp_one_entry_mem
import Theorems.hex_e5.hex_74.Thm_GlobalTheory_CompanionTheory_HeckeNilp_conj_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeNilp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ} (d : Fin 2 → ℕ) (hd : ∑ a, d a = N)
namespace GlobalTheory.CompanionTheory.HeckeNilp
theorem _root_.solution {m r : ℕ} (hmr : m ≤ r) (x : GL (Fin N) k)
    (hx : x ∈ unipRad k (stdBlocks d hd))
    (hi : ∀ i j, (x : Matrix (Fin N) (Fin N) k) i j * ((Zls.unif k : 𝒪[k]) : k) ^ (r - m) ∈ 𝒪[k])
    (hi' : ∀ i j, ((x⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j *
      ((Zls.unif k : 𝒪[k]) : k) ^ (r - m) ∈ 𝒪[k]) :
    Zls.diagPow k N (r • Zls.omegaVec N (d 0)) * x *
      (Zls.diagPow k N (r • Zls.omegaVec N (d 0)))⁻¹ ∈ Zls.Km k N m := by
  set D := Zls.diagPow k N (r • Zls.omegaVec N (d 0)) with hD
  have hc : (((Zls.unif k ^ m : 𝒪[k])) : k) ∈ 𝒪[k] := (Zls.unif k ^ m).2
  have hint : ∀ z : GL (Fin N) k, (∀ i j, ∃ y ∈ 𝒪[k], y * (((Zls.unif k ^ m : 𝒪[k])) : k) =
      (z : Matrix (Fin N) (Fin N) k) i j - (1 : Matrix (Fin N) (Fin N) k) i j) →
      ∀ i j, (z : Matrix (Fin N) (Fin N) k) i j ∈ 𝒪[k] := fun z hz i j => by
    obtain ⟨y, hy, e⟩ := hz i j
    have : (z : Matrix (Fin N) (Fin N) k) i j =
        y * (((Zls.unif k ^ m : 𝒪[k])) : k) + (1 : Matrix (Fin N) (Fin N) k) i j := by
      rw [e]; ring
    rw [this]
    exact add_mem (mul_mem hy hc) (one_entry_mem i j)
  have h1 := conj_entries d hd hmr x hx hi
  have h2 := conj_entries d hd hmr x⁻¹ (inv_mem hx) hi'
  have hinv : (D * x * D⁻¹)⁻¹ = D * x⁻¹ * D⁻¹ := by group
  refine mem_Km_of_entries m _ (hint _ h1) ?_ h1
  rw [hinv]
  exact hint _ h2
end GlobalTheory.CompanionTheory.HeckeNilp
