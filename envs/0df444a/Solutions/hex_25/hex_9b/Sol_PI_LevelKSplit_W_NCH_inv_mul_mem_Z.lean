-- Prove2me | solution 1 for PI.LevelKSplit.W.NCH.inv_mul_mem_Z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:22:07.885129+00:00
-- url     : https://prove2.me/submissions/e4f9dae1-bb26-464a-bee5-713fd76fb50d

import Mathlib
import Definitions.hex_30.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_UnipotentRadicalActionFormula
import Definitions.hex_f9.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_NCDefs
import Definitions.hex_d4.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ToMatrixLin
import Definitions.hex_06.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_HeisenbergCocycleMemCentre
import Theorems.hex_ed.hex_bd.Thm_PI_LevelKSplit_W_NCH_sHG_mem
import Theorems.hex_34.hex_2d.Thm_PI_LevelKSplit_W_NCH_yH_sHG
import Theorems.hex_7a.hex_7d.Thm_PI_LevelKSplit_W_NCH_unipotent_radical_action

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.NCH
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub PI.VolSemiDirect.W PI.VolSemiDirect.W.PG
  PI.VolSemiDirect.W.PG.Dat
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
variable (hJ : IsHermND σ J) (H : (datR R σ J P T).Hyp) {half : R ⊗[F] E}
  (hh : Half (datR R σ J P T) half)
include hJ H hh
namespace PI.LevelKSplit.W.NCH
theorem _root_.solution {g : HA R σ J} (hg : g ∈ PI.LevelKSplit.W.NC.LevelUnipotentSubgroup R σ J P) :
    (sHG hJ H hh (isWp_yH hJ H hh g))⁻¹ * g ∈ PI.LevelKSplit.W.NC.Zsub R σ J P := by
  refine ⟨(Nsub R σ J P).mul_mem ((Nsub R σ J P).inv_mem (sHG_mem hJ H hh _).1) hg.1,
    fun v hv => ?_⟩
  have e : lin R σ J g v = lin R σ J (sHG hJ H hh (isWp_yH hJ H hh g)) v := by
    rw [unipotent_radical_action hJ H hh hg hv, unipotent_radical_action hJ H hh (sHG_mem hJ H hh _) hv]
    simp only [yH_sHG]
  rw [lin_mul, e, lin_inv_lin]
end PI.LevelKSplit.W.NCH
