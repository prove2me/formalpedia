-- Prove2me | solution 1 for Formalism.IndefR.U2.typ0Of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:26:33.151766+00:00
-- url     : https://prove2.me/submissions/403d9837-8afe-406d-90b2-1fd8fd860492

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Theorems.hex_61.hex_91.Thm_Formalism_IndefR_U2_sys_of_occ
import Theorems.hex_55.hex_0e.Thm_Formalism_IndefR_U2_mem_eigPart
import Theorems.hex_55.hex_df.Thm_Formalism_L2_Col_eigSum_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
namespace Formalism.IndefR.U2
theorem _root_.solution : @ZeroTypeCondition K _ _ _ G _ _ Pl0 I0 Ty T m := by
  intro A3 X P0 ψ0 P1 ψ1 hW hTh hPW j x hx
  have hne : eigPart (hW j A3.A.fam.μ0) (fun i => A3.A.fam.v0.embedding (x i)) ⊓ goodW A3 X j ≠ ⊥ := hx.2
  obtain ⟨w, hwm, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hle : goodW A3 X j ≤ Formalism.L2.Col.eigSum (hW j A3.A.fam.μ0) (fun c => ∃ p : A3.fam3.base3.Ix,
      cxSys A3.fam3.base3.v0.embedding ((A3.liftI j A3.A.fam.μ0).HasRes3 (A3.fam3.tr3 j p.1)) c) := by
    unfold goodW
    rw [← (hPW j).2]
    refine iSup_le fun p => inf_le_left.trans ?_
    rw [hTh.parts j p]
    exact Formalism.L2.Col.eigSum_mono fun c hc => ⟨p, hc⟩
  obtain ⟨p, y, hy, hyx⟩ := sys_of_occ (hTh.comm j) hle (mem_eigPart.mp (Submodule.mem_inf.mp hwm).1)
    (Submodule.mem_inf.mp hwm).2 hw0
  have hyx' : y = x := funext fun i => A3.A.fam.v0.embedding.injective (congrFun hyx i).symm
  subst hyx'
  exact ⟨p.1, p.2, hy⟩
end Formalism.IndefR.U2
