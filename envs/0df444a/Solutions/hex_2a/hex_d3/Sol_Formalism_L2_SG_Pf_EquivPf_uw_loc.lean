-- Prove2me | solution 1 for Formalism.L2.SG.Pf.EquivPf.uw_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:47:55.669586+00:00
-- url     : https://prove2.me/submissions/77e1ee90-a755-4569-adeb-d3dd034ad3ee

import Mathlib
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Theorems.hex_04.hex_e3.Thm_Formalism_L2_SG_Pf_EquivPf_frame_of_tr
import Theorems.hex_fd.hex_ad.Thm_Formalism_L2_SG_Pf_EquivPf_Qm_of_tr
import Theorems.hex_a9.hex_7d.Thm_Formalism_L2_SG_Pf_EquivPf_Qi_of_tr
import Theorems.hex_26.hex_22.Thm_Formalism_L2_SG_Pf_WFL_conj_mem_UWset
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WFL
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.EquivPf
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.EquivPf
theorem _root_.solution {n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) (Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ)
    (Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ) (h1 : Qi * Q = 1) (h2 : Q * Qi = 1)
    (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Hpk k r) (e f : Fin r → Fin n → ℂ) (c d : Fin r → ℂ)
    (hcolE : ∀ a, Q *ᵥ Pi.single (eI k r a) 1 = c a • e a)
    (hcolF : ∀ a, Q *ᵥ Pi.single (esI k r a) 1 = d a • f a) (z : Fin n → ℂ)
    {s : Matrix (Fin n) (Fin n) ℂ} (hU : sᴴ * Formalism.REAL.Jm ε * s = Formalism.REAL.Jm ε) (he : ∀ a, s *ᵥ e a = e a)
    (hf : ∀ a, s *ᵥ f a = f a) (hz : s *ᵥ z = z) : Qi * s * Q ∈ UWset k r (Qi *ᵥ z) := by
  subst hn
  have hF := frame_of_tr hg
  have hzQ : Qm (fun a => Q *ᵥ bvec (eI k r a)) (fun a => Q *ᵥ bvec (esI k r a))
      (fun c : Fin k => Q *ᵥ bvec (wI k r ⟨c.val, by omega⟩)) (Q *ᵥ bvec (wI k r (Fin.last k))) *ᵥ (Qi *ᵥ z) = z := by
    rw [Qm_of_tr, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have he' : ∀ a, s *ᵥ (Q *ᵥ bvec (eI k r a)) = Q *ᵥ bvec (eI k r a) := fun a => by
    show s *ᵥ (Q *ᵥ Pi.single (eI k r a) 1) = Q *ᵥ Pi.single (eI k r a) 1
    rw [hcolE, Matrix.mulVec_smul, he]
  have hf' : ∀ a, s *ᵥ (Q *ᵥ bvec (esI k r a)) = Q *ᵥ bvec (esI k r a) := fun a => by
    show s *ᵥ (Q *ᵥ Pi.single (esI k r a) 1) = Q *ᵥ Pi.single (esI k r a) 1
    rw [hcolF, Matrix.mulVec_smul, hf]
  have h := conj_mem_UWset hF hzQ hU he' hf' hz
  rwa [Qm_of_tr, Qi_of_tr h2 hg] at h
end Formalism.L2.SG.Pf.EquivPf
