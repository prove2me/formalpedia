-- Prove2me | solution 1 for PI.OmLocU.rem_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:15:36.822199+00:00
-- url     : https://prove2.me/submissions/bbb8287e-7e02-469d-b162-3398b2ed8f96

import Mathlib
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Theorems.hex_78.hex_14.Thm_PI_OmLocU_hR_mem_oEv
import Theorems.hex_0c.hex_f4.Thm_PI_OmLocU_hR_smul_smul
import Theorems.hex_eb.hex_d1.Thm_PI_OmLocU_sc_mul_mem_oEv
import Theorems.hex_1a.hex_da.Thm_PI_OmLocU_mem_hN
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (hSD : IsSDLoc σ J v Λ) (ϖ : Fv F v) (h0 : ϖ ≠ 0)
    (hint : ϖ ∈ v.adicCompletionIntegers F) {a k : ℕ} {Z W : TupV (E := E) v n a}
    (hZ : Z ∈ lamN v Λ ϖ a 0) (hW : W ∈ lamN v Λ ϖ a k) (z : HermR (Fv F v) σ a)
    (hz : (z : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) = crossM σ J Z W + gramR (Fv F v) σ J W) :
    z ∈ hN σ v ϖ a (k + 1) := by
  unfold lamN PI.VolStabSW.smulSub at hZ hW
  obtain ⟨Z', hZ', rfl⟩ := AddSubgroup.mem_map.1 hZ
  obtain ⟨W', hW', rfl⟩ := AddSubgroup.mem_map.1 hW
  rw [mem_hN σ v ϖ h0]
  intro i j
  have hm : ∀ r t : Fv F v, sc (E := E) v (r * t) = sc (E := E) v r * sc (E := E) v t := by
    intro r t
    show algebraMap (Fv F v) (Fv F v ⊗[F] E) (r * t) =
      algebraMap (Fv F v) (Fv F v ⊗[F] E) r * algebraMap (Fv F v) (Fv F v ⊗[F] E) t
    exact map_mul _ _ _
  refine ⟨hR (Fv F v) σ J (Z' i) (W' j) + hR (Fv F v) σ J (W' i) (Z' j) +
      sc (E := E) v (ϖ ^ k) * hR (Fv F v) σ J (W' i) (W' j),
    oEv_add v (oEv_add v (hR_mem_oEv σ J v Λ hSD (hZ' i) (hW' j)) (hR_mem_oEv σ J v Λ hSD (hW' i) (hZ' j)))
      (sc_mul_mem_oEv v (pow_mem hint k) (hR_mem_oEv σ J v Λ hSD (hW' i) (hW' j))), ?_⟩
  rw [hz]
  show hR (Fv F v) σ J ((ϖ ^ (0 + 1)) • Z' i) ((ϖ ^ (k + 1)) • W' j) +
      hR (Fv F v) σ J ((ϖ ^ (k + 1)) • W' i) ((ϖ ^ (0 + 1)) • Z' j) +
      hR (Fv F v) σ J ((ϖ ^ (k + 1)) • W' i) ((ϖ ^ (k + 1)) • W' j) = _
  rw [hR_smul_smul, hR_smul_smul, hR_smul_smul]
  have e1 : ϖ ^ (0 + 1) * ϖ ^ (k + 1) = ϖ ^ (k + 1 + 1) := by ring
  have e2 : ϖ ^ (k + 1) * ϖ ^ (0 + 1) = ϖ ^ (k + 1 + 1) := by ring
  have e3 : ϖ ^ (k + 1) * ϖ ^ (k + 1) = ϖ ^ (k + 1 + 1) * ϖ ^ k := by ring
  rw [e1, e2, e3, hm]
  ring
end PI.OmLocU
