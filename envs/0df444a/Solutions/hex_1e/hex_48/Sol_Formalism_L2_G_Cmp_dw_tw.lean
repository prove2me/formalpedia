-- Prove2me | solution 1 for Formalism.L2.G.Cmp.dw_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:42:56.624714+00:00
-- url     : https://prove2.me/submissions/88be4800-2e5c-42f0-a57b-a0a7521220ef

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model
namespace Formalism.L2.G.Cmp
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (g h : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : IsUnit g.det)
    (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) (hF : F ∈ deltaLTw O Kf m lam h) :
    (g.det ^ (-(lam (Fin.last m)))) • rowAct Kf g⁻¹ F ∈ deltaLTw O Kf m lam (g * h) := by
  obtain ⟨F0, hF0, rfl⟩ := hF
  obtain ⟨f, hf, hfe⟩ := hF0
  have hfe' : map (algebraMap O Kf) f = rowAct Kf h F0 := hfe
  refine ⟨rowAct Kf g⁻¹ F0, ?_, ?_⟩
  · refine ⟨f, hf, ?_⟩
    change map (algebraMap O Kf) f = rowAct Kf (g * h) (rowAct Kf g⁻¹ F0)
    have e1 : rowAct Kf (g * h) (rowAct Kf g⁻¹ F0) = rowAct Kf h F0 := by
      have h1 := rowActMul Kf (m + 1) (m + 1) (g * h) g⁻¹
      have h2 : g⁻¹ * (g * h) = h := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul g hg, Matrix.one_mul]
      rw [h2] at h1
      exact congrArg (fun f => f F0) h1
    rw [e1]
    exact hfe'
  · show (g * h).det ^ (-(lam (Fin.last m))) • rowAct Kf g⁻¹ F0 =
      g.det ^ (-(lam (Fin.last m))) • rowAct Kf g⁻¹ (h.det ^ (-(lam (Fin.last m))) • F0)
    rw [map_smul, smul_smul, Matrix.det_mul, mul_zpow]
end Formalism.L2.G.Cmp
