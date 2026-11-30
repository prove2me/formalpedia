-- Prove2me | solution 1 for PI.LevelKSplit.W.SemiA.mul_inv_piG_mem_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T10:43:25.756353+00:00
-- url     : https://prove2.me/submissions/1a6781b5-5a75-4ea8-97bf-21398c36f223

import Mathlib
import Definitions.hex_d4.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_ToMatrixLin
import Definitions.hex_43.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_MulInvPiGMemN
import Theorems.hex_2c.hex_18.Thm_PI_LevelKSplit_W_SemiA_S_e
import Theorems.hex_6d.hex_9b.Thm_PI_LevelKSplit_W_SemiA_datR_h
import Theorems.hex_04.hex_c5.Thm_PI_LevelKSplit_W_SemiA_datR_hyp
import Theorems.hex_dc.hex_9e.Thm_PI_LevelKSplit_W_SemiA_lin_piG
import Theorems.hex_08.hex_e9.Thm_PI_LevelKSplit_W_SemiA_mapW_S
import Theorems.hex_61.hex_d8.Thm_PI_LevelKSplit_W_SemiA_mapX_S
import Theorems.hex_3a.hex_3c.Thm_PI_LevelKSplit_W_SemiA_spanR_le
import Theorems.hex_ee.hex_6d.Thm_PI_LevelKSplit_W_SemiA_span_le_spanR
import Theorems.hex_99.hex_dd.Thm_PI_LevelKSplit_W_SemiA_stabilizer_fixes_tail_coords
import Theorems.hex_fd.hex_8d.Thm_PI_LevelKSplit_W_SemiG_Dat_N_part
import Theorems.hex_76.hex_38.Thm_PI_LevelKSplit_W_SemiG_Dat_Pi_e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.SemiA
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {r : ℕ} {P : Frame E M r} {T : F}
  (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T)
include hσσ hJ hP
namespace PI.LevelKSplit.W.SemiA
theorem _root_.solution {s : HA R σ J} (hs : s ∈ Ssub R σ J P) :
    s * (piG hσσ hJ hP s hs)⁻¹ ∈ Nsub R σ J P := by
  have H := datR_hyp (R := R) hσσ hJ hP
  set π := piG hσσ hJ hP s hs with hπ
  have hpe : ∀ b, lin R σ J π (ratV (F := F) R (P.e b)) = ratV (F := F) R (P.e b) := fun b => by
    rw [hπ, lin_piG]
    exact SemiG.Dat.Pi_e H _ b
  have hpie : ∀ b, lin R σ J π⁻¹ (ratV (F := F) R (P.e b)) = ratV (F := F) R (P.e b) := fun b => by
    conv_lhs => rw [← hpe b]
    rw [lin_inv_lin]
  refine ⟨fun b => ?_, fun v hv => ?_⟩
  · rw [lin_mul, hpie]
    exact S_e hs b
  · set u := lin R σ J π⁻¹ v with hu
    have hu' : ∀ a, (datR R σ J P T).h ((datR R σ J P T).e a) u = 0 := fun a => by
      rw [datR_h]
      show hR R σ J (ratV (F := F) R (P.e a)) u = 0
      rw [← hR_lin π, hpe, hu, lin_lin_inv]
      exact hv a
    have hZ : lin R σ J s (datR R σ J P T).z - (datR R σ J P T).z ∈
        Submodule.span (R ⊗[F] E) (Set.range (datR R σ J P T).e) :=
      spanR_le Set.univ (stabilizer_fixes_tail_coords hs)
    have h1 := SemiG.Dat.N_part H (mapX_S hs) (mapW_S hs) hZ u hu'
    have h2 : (datR R σ J P T).Pi (lin R σ J s) u = v := by
      rw [← lin_piG hσσ hJ hP s hs, ← hπ, hu, lin_lin_inv]
    rw [h2] at h1
    rw [lin_mul, ← hu]
    exact span_le_spanR h1
end PI.LevelKSplit.W.SemiA
