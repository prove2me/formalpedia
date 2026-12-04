-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.coreOfProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:53:56.679673+00:00
-- url     : https://prove2.me/submissions/1fdd105f-cbd3-4ca9-903d-700921651d6e

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
import Theorems.hex_16.hex_bd.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_zs_mL
import Theorems.hex_cd.hex_50.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_Mo_le_Qs
import Theorems.hex_fc.hex_4c.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_flag
import Theorems.hex_4e.hex_32.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_bw_Gk
import Theorems.hex_cd.hex_c4.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_adj
import Theorems.hex_db.hex_c3.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_pow_Lf
import Theorems.hex_1f.hex_a8.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_pow_Y
import Theorems.hex_cb.hex_ee.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_decomp
import Theorems.hex_e8.hex_d2.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_dual_zero
import Theorems.hex_05.hex_c2.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_sigA_smul_bwd_sum_eq
import Theorems.hex_50.hex_1f.Thm_Formalism_L2_SG_Pf_reference_frame_congruences
import Theorems.hex_2c.hex_9b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sig
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_c9.hex_7e.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_symm
import Theorems.hex_37.hex_b5.Thm_Formalism_L2_SG_PoincareInHH_Cut_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution {D : D7} (X : HidaSetting D) : CoreOfProj X := by
  intro hP κ hκ hκi Y hYL hYM hYo v hv
  set M := X.B.I.fmat κ with hMdef
  have hvL : v ∈ X.B.I.Lf := hYL hv
  set z := ((M - 1) ^ D.R.k) *ᵥ v with hzdef
  have hzY : z ∈ Y := pow_Y X κ Y hYM _ v hv
  have hzL : z ∈ X.B.I.Lf := hYL hzY

  have ha : ∀ i, ZMod' X.B.I X.B.g (hA X.B.I (X.bw i) z) := by
    intro i
    rw [hzdef, adj X κ]
    have hG : ((X.B.I.fmat κ⁻¹ - 1) ^ D.R.k) *ᵥ X.bw i ∈ Gm X 0 :=
      flag X hκi D.R.k le_rfl (X.bw i) (bw_Gk X i)
    have hle : Gm X 0 ≤ unitaryCongruence.Qs X.B.I X.B.g v := by
      refine Mo_le_Qs X hvL _ ?_
      rintro s (⟨a, rfl⟩ | ⟨j, hj, _⟩)
      · rw [unitaryCongruence.hA_symm X.B.I (X.e0 a) v]
        exact unitaryCongruence.Z_sig X.B.I X.B.g ((hYo v hv).1 a).1
      · exact absurd hj (Nat.not_lt_zero _)
    have hq : ZMod' X.B.I X.B.g (hA X.B.I v (((X.B.I.fmat κ⁻¹ - 1) ^ D.R.k) *ᵥ X.bw i)) := hle hG
    rw [unitaryCongruence.hA_symm X.B.I v]
    exact unitaryCongruence.Z_sig X.B.I X.B.g hq

  have hb : ∀ i, ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) z) := by
    intro i
    set v1 := ∑ j, hA X.B.I (X.bwd j) v • X.bw j with hv1
    set v2 := ∑ j, hA X.B.I (X.bw j) v • X.bwd j with hv2
    have hm : v - v1 - v2 ∈ mL X.B.I X.B.g := decomp X hP hvL (hYo v hv)
    have hsplit : z = ((M - 1) ^ D.R.k) *ᵥ v1 + ((M - 1) ^ D.R.k) *ᵥ v2 +
        ((M - 1) ^ D.R.k) *ᵥ (v - v1 - v2) := by
      rw [hzdef, ← mulVec_add, ← mulVec_add]; congr 1; abel
    rw [hsplit, unitaryCongruence.hA_add_right, unitaryCongruence.hA_add_right]
    refine unitaryCongruence.Z_add X.B.I X.B.g (unitaryCongruence.Z_add X.B.I X.B.g ?_ ?_) ?_
    · have hv1G : v1 ∈ Gm X D.R.k :=
        Submodule.sum_mem _ fun j _ =>
          intsmul_mem X (unitaryCongruence.hA_int X.B.I (X.vectorsInLattice.2.2 j).2 hvL) (bw_Gk X j)
      have hG := flag X hκ D.R.k le_rfl v1 hv1G
      have hle : Gm X 0 ≤ unitaryCongruence.Qs X.B.I X.B.g (X.bwd i) := by
        refine Mo_le_Qs X (X.vectorsInLattice.2.2 i).2 _ ?_
        rintro s (⟨a, rfl⟩ | ⟨j, hj, _⟩)
        · exact (reference_frame_congruences X).2.2.1 i a
        · exact absurd hj (Nat.not_lt_zero _)
      exact hle hG
    · rw [dual_zero X i _ (by rw [hv2, ← mulVec_smul, ← sigA_smul_bwd_sum_eq X])]
      exact unitaryCongruence.Z_zero X.B.I X.B.g
    · exact Z_right X (X.vectorsInLattice.2.2 i).2
        (mL_pres X _ (pow_Lf X hκ.1 D.R.k) _ hm)

  have hd := decomp X hP hzL (hYo z hzY)
  have h1 : ∑ i, hA X.B.I (X.bwd i) z • X.bw i ∈ mL X.B.I X.B.g :=
    Submodule.sum_mem _ fun i _ => zs_mL X (hb i) (X.vectorsInLattice.2.2 i).1
  have h2 : ∑ i, hA X.B.I (X.bw i) z • X.bwd i ∈ mL X.B.I X.B.g :=
    Submodule.sum_mem _ fun i _ => zs_mL X (ha i) (X.vectorsInLattice.2.2 i).2
  have he : z = (z - ∑ i, hA X.B.I (X.bwd i) z • X.bw i - ∑ i, hA X.B.I (X.bw i) z • X.bwd i) +
      ∑ i, hA X.B.I (X.bwd i) z • X.bw i + ∑ i, hA X.B.I (X.bw i) z • X.bwd i := by abel
  rw [he]
  exact Submodule.add_mem _ (Submodule.add_mem _ hd h1) h2
end Formalism.L2.SG.PoincareInHH.Cut.GU
