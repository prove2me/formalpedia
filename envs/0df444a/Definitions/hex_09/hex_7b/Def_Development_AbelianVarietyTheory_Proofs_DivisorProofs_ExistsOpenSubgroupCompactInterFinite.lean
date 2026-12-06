-- Prove2me | Definitions.hex_09.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupCompactInterFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupCompactInterFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:43:31.243781+00:00
-- url     : https://prove2.me/theorems/097b534e-ac88-599e-abe1-93f65e19a9da
-- title:
--   Exists Open Subgroup Compact Inter Finite
-- statement:
--   Definitions and structural lemmas for Exists Open Subgroup Compact Inter Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupCompactInterFinite.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_a7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactPreimage
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.ThetaCplV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F) in

def intFinPart : Subring (AF F) where
  carrier := {a | a.2 ∈ Formalism.UG.intAd F}
  mul_mem' := fun {a b} ha hb => show (a * b).2 ∈ Formalism.UG.intAd F from mul_mem ha hb
  one_mem' := one_mem (Formalism.UG.intAd F)
  add_mem' := fun {a b} ha hb => show (a + b).2 ∈ Formalism.UG.intAd F from add_mem ha hb
  zero_mem' := zero_mem (Formalism.UG.intAd F)
  neg_mem' := fun {a} ha => show (-a).2 ∈ Formalism.UG.intAd F from neg_mem ha
variable (F E) in

def intFinE : Subring (AE F E) :=
  Subring.closure {x | ∃ a ∈ intFinPart F, ∃ β : 𝓞 E, x = a ⊗ₜ[F] (β : E)}
variable (F) in

def finIdem : AF F := ((0, 1) : Ainf F × Af F)
variable (F E) in

def infPartE : AE F E →ₐ[F] Ainf F ⊗[F] E := Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)
variable (F E) in

def infInclE : Ainf F ⊗[F] E →ₗ[F] AE F E :=
  TensorProduct.map (LinearMap.inl F (Ainf F) (Af F)) LinearMap.id
def intLevel (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Subgroup (UA σ J) where
  carrier := {g | ∀ i j, mat g i j ∈ intFinE F E ∧ mat g⁻¹ i j ∈ intFinE F E}
  one_mem' := by
    intro i j
    have h1 : mat (1 : UA σ J) = 1 := rfl
    rw [inv_one, h1]
    have : (1 : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ intFinE F E := by
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact ⟨this, this⟩
  mul_mem' := by
    intro a b ha hb i j
    have hm : ∀ x y : UA σ J, mat (x * y) = mat x * mat y := fun _ _ => rfl
    refine ⟨?_, ?_⟩
    · rw [hm, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (ha i l).1 (hb l j).1
    · rw [mul_inv_rev, hm, Matrix.mul_apply]
      exact sum_mem fun l _ => mul_mem (hb i l).2 (ha l j).2
  inv_mem' := by
    intro a ha i j
    rw [inv_inv]
    exact ⟨(ha i j).2, (ha i j).1⟩
end GlobalTheory.ThetaCplV


