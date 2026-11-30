-- Prove2me | solution 1 for GlobalTheory.LKLoc.isCompact_Kint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:41.395147+00:00
-- url     : https://prove2.me/submissions/223d74e1-b708-4691-863c-d6decafd9652

import Mathlib
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
import Theorems.hex_36.hex_53.Thm_GlobalTheory_LKLoc_mem_intR_iff_norm_le_one
import Theorems.hex_dd.hex_39.Thm_GlobalTheory_LKLoc_mem_Kint_iff_integral_entries
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_04.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_Kn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
open GlobalTheory GlobalTheory.LKLoc
namespace GlobalTheory.LKLoc
theorem _root_.solution (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (hK : FiniteDimensional ℚ_[p] K)
    (n r : ℕ) (hr : 0 < r) : IsCompact (Kint p K n r : Set (GL (Fin n) (Kn p K r))) := by
  haveI : FiniteDimensional ℚ_[p] (Kn p K r) := finiteDimensional_Kn p K hK hr
  haveI : ProperSpace (Kn p K r) := FiniteDimensional.proper ℚ_[p] (Kn p K r)
  set L := Kn p K r
  let Mset : Set (Matrix (Fin n) (Fin n) L) := {A | ∀ i j, A i j ∈ intR p K r}
  have hMset : Mset = Set.univ.pi (fun _ : Fin n => Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : L) 1) := by
    ext A
    show (∀ i j, A i j ∈ intR p K r) ↔ _
    constructor
    · intro h i _ j _
      show A i j ∈ Metric.closedBall (0 : L) 1
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (mem_intR_iff_norm_le_one p K r _).1 (h i j)
    · intro h i j
      have h' : A i j ∈ Metric.closedBall (0 : L) 1 := h i trivial j trivial
      rw [Metric.mem_closedBall, dist_zero_right] at h'
      exact (mem_intR_iff_norm_le_one p K r _).2 h'
  have hM : IsCompact Mset := by
    rw [hMset]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hM' : IsCompact (MulOpposite.unop ⁻¹' Mset) := by
    have : MulOpposite.unop ⁻¹' Mset = MulOpposite.op '' Mset :=
      Set.ext fun x => ⟨fun h => ⟨x.unop, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
    rw [this]
    exact hM.image MulOpposite.continuous_op
  let S : Set (Matrix (Fin n) (Fin n) L × (Matrix (Fin n) (Fin n) L)ᵐᵒᵖ) :=
    (Mset ×ˢ (MulOpposite.unop ⁻¹' Mset)) ∩ {x | x.1 * x.2.unop = 1} ∩ {x | x.2.unop * x.1 = 1}
  have hS : IsCompact S := by
    have hc1 : Continuous fun x : Matrix (Fin n) (Fin n) L × (Matrix (Fin n) (Fin n) L)ᵐᵒᵖ => x.1 * x.2.unop :=
      continuous_fst.matrix_mul (MulOpposite.continuous_unop.comp continuous_snd)
    have hc2 : Continuous fun x : Matrix (Fin n) (Fin n) L × (Matrix (Fin n) (Fin n) L)ᵐᵒᵖ => x.2.unop * x.1 :=
      (MulOpposite.continuous_unop.comp continuous_snd).matrix_mul continuous_fst
    exact ((hM.prod hM').inter_right (isClosed_eq hc1 continuous_const)).inter_right
      (isClosed_eq hc2 continuous_const)
  rw [Units.isEmbedding_embedProduct.isCompact_iff]
  convert hS using 1
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_Kint_iff_integral_entries p K n r u).1 hu
    exact ⟨⟨⟨h1, h2⟩, u.mul_inv⟩, u.inv_mul⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨x.1, x.2.unop, h3, h4⟩, (mem_Kint_iff_integral_entries p K n r _).2 ⟨h1, h2⟩, ?_⟩
    rfl
end GlobalTheory.LKLoc
