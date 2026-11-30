-- Prove2me | Definitions.hex_73.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCellOfUnipotentIwahoriProduct
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCellOfUnipotentIwahoriProduct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T07:25:18.515667+00:00
-- url     : https://prove2.me/theorems/737320eb-5ef9-5997-90d5-b3addec45427
-- title:
--   Mem Cell Of Unipotent Iwahori Product
-- statement:
--   Definitions and structural lemmas for Mem Cell Of Unipotent Iwahori Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemCellOfUnipotentIwahoriProduct.lean

import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipMulMemCell
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationEqUniformizer
import Theorems.hex_73.hex_e0.Thm_GlobalTheory_IwaCell_mul_mem_cell
import Theorems.hex_9e.hex_c4.Thm_GlobalTheory_IwaCell_tD_add
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_IwaStep_conj_mem_unipLowerOne
import Theorems.hex_ef.hex_cc.Thm_GlobalTheory_IwahoriTraceProof_conj_mem_unipB
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_IwahoriTraceProof_iwahori_factorisation
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_SmGL_KOne_le_iwahori
import Theorems.hex_c1.hex_ac.Thm_GlobalTheory_SmGL_iwahori_le_KO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IwaCell
namespace GlobalTheory.IwaCell
theorem right_translate_mem_cell (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (m : ℕ) (ϖ : kˣ) (hϖ : ord k ϖ = 1) (b d : Fin m → ℤ) (hd : Monotone d) (g : GL (Fin m) k)
    (hg : ∃ u ∈ unipB k (Fin m), ∃ i ∈ iwahori k (Fin m), g * tD ϖ d = u * tD ϖ (b + d) * i) :
    g ∈ cell ϖ b := by
  obtain ⟨u, hu, i, hi, e⟩ := hg
  obtain ⟨n, hn, c, hc, l, hl, rfl⟩ := GlobalTheory.IwahoriTraceProof.iwahori_factorisation hi
  have hl' := GlobalTheory.IwaStep.conj_mem_unipLowerOne hϖ hd hl
  have hnB : tD ϖ d * n * (tD ϖ d)⁻¹ ∈ unipB k (Fin m) := GlobalTheory.IwahoriTraceProof.conj_mem_unipB _ hn.1
  have hnB' : tD ϖ b * (tD ϖ d * n * (tD ϖ d)⁻¹) * (tD ϖ b)⁻¹ ∈ unipB k (Fin m) :=
    GlobalTheory.IwahoriTraceProof.conj_mem_unipB _ hnB
  have hK : diagT k (Fin m) c * (tD ϖ d * l * (tD ϖ d)⁻¹) ∈ KO k (Fin m) :=
    iwahori_le_KO k (Fin m) (mul_mem (diagT_mem_iwahori hc) (KOne_le_iwahori k (Fin m) hl'.2))
  have hcomm : tD ϖ d * diagT k (Fin m) c = diagT k (Fin m) c * tD ϖ d := by
    rw [tD, ← map_mul, ← map_mul, mul_comm]
  have hg : g = (u * (tD ϖ b * (tD ϖ d * n * (tD ϖ d)⁻¹) * (tD ϖ b)⁻¹)) * tD ϖ b *
      (diagT k (Fin m) c * (tD ϖ d * l * (tD ϖ d)⁻¹)) := by
    have e2 : g = u * tD ϖ (b + d) * (n * diagT k (Fin m) c * l) * (tD ϖ d)⁻¹ := by
      rw [← e]; group
    rw [e2, tD_add]
    have h3 : (tD ϖ d)⁻¹ * diagT k (Fin m) c * tD ϖ d = diagT k (Fin m) c := by
      rw [mul_assoc, ← hcomm]; group
    calc u * (tD ϖ b * tD ϖ d) * (n * diagT k (Fin m) c * l) * (tD ϖ d)⁻¹
        = u * (tD ϖ b * tD ϖ d) * (n * ((tD ϖ d)⁻¹ * diagT k (Fin m) c * tD ϖ d) * l) * (tD ϖ d)⁻¹ := by rw [h3]
      _ = _ := by group
  rw [hg]
  exact mul_mem_cell (mul_mem hu hnB') hK
example : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m : ℕ) (ϖ : kˣ), ord k ϖ = 1 → ∀ (b d : Fin m → ℤ), Monotone d → ∀ g : GL (Fin m) k, (∃ u ∈ unipB k (Fin m), ∃ i ∈ iwahori k (Fin m), g * tD ϖ d = u * tD ϖ (b + d) * i) → g ∈ cell ϖ b := right_translate_mem_cell
end GlobalTheory.IwaCell


