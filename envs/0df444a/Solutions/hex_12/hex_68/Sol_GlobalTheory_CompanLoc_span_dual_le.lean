-- Prove2me | solution 1 for GlobalTheory.CompanLoc.span_dual_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:36.496118+00:00
-- url     : https://prove2.me/submissions/d366f7e7-3742-4f1c-8c19-f48d1aae7d6c

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
import Theorems.hex_d0.hex_0c.Thm_GlobalTheory_CompanLoc_conjO_mem_hcompl
import Theorems.hex_f7.hex_33.Thm_GlobalTheory_CompanLoc_hform_smul_left
import Theorems.hex_f5.hex_c4.Thm_GlobalTheory_CompanLoc_hform_smul_right
import Theorems.hex_5a.hex_7a.Thm_GlobalTheory_CompanLoc_hform_add_left
import Theorems.hex_d2.hex_d3.Thm_GlobalTheory_CompanLoc_hform_zero_left
import Theorems.hex_31.hex_92.Thm_GlobalTheory_CompanLoc_smul_coe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_d0.Thm_Reformulated_AutPerF_CK_smul_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F
noncomputable section
open GlobalTheory GlobalTheory.CompanLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.CompanLoc
theorem _root_.solution {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (Q : Ideal (𝓞 E)) (Λ Λ₁ : Submodule (𝓞 E) (Fin N → E))
    (hfg : Λ₁.FG) (h : Λ₁ ≤ Formalism.HermitianLatticesTheory.loc (K := E) Q Λ) :
    Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (starRingEnd E) J Λ) ≤
      Formalism.HermitianLatticesTheory.loc (K := E) Q (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (starRingEnd E) J Λ₁)) := by
  classical
  obtain ⟨s, rfl⟩ := hfg
  have hg : ∀ g ∈ s, ∃ t ∈ Formalism.HermitianLatticesTheory.hcompl (K := E) Q, t • g ∈ Λ := fun g hg => h (Submodule.subset_span hg)
  choose t ht hts using hg
  set u : 𝓞 E := ∏ g ∈ s.attach, conjO (t g.1 g.2) with hu
  have hu_mem : u ∈ Formalism.HermitianLatticesTheory.hcompl (K := E) Q :=
    Submonoid.prod_mem _ fun g _ => conjO_mem_hcompl Q (ht g.1 g.2)
  rw [Submodule.span_le]
  intro y hy
  refine ⟨u, hu_mem, Submodule.subset_span ?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem g hgs =>
    rw [smul_coe, hform_smul_right]
    have e : u = (∏ g' ∈ s.attach.erase ⟨g, hgs⟩, conjO (t g'.1 g'.2)) * conjO (t g hgs) := by
      rw [hu]
      exact (Finset.prod_erase_mul _ _ (Finset.mem_attach _ _)).symm
    have h2 : Formalism.UG.hform (starRingEnd E) J (t g hgs • g) y ∈ (algebraMap (𝓞 E) E).range := hy _ (hts g hgs)
    rw [smul_coe, hform_smul_left] at h2
    rw [e, show ∀ A B : 𝓞 E, ((A * B : 𝓞 E) : E) = (A : E) * (B : E) from fun _ _ => rfl, mul_assoc]
    refine Subring.mul_mem _ ⟨_, rfl⟩ ?_
    exact h2
  | zero => rw [hform_zero_left]; exact Subring.zero_mem _
  | add x x' _ _ hx hx' => rw [hform_add_left]; exact Subring.add_mem _ hx hx'
  | smul c x _ hx =>
    rw [smul_coe, hform_smul_left]
    exact Subring.mul_mem _ ⟨conjO c, rfl⟩ hx
end GlobalTheory.CompanLoc
