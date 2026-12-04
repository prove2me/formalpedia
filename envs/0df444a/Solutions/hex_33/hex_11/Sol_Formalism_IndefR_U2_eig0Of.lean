-- Prove2me | solution 1 for Formalism.IndefR.U2.eig0Of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:45:29.477592+00:00
-- url     : https://prove2.me/submissions/99763e30-7508-4c19-b64e-e2f74fcba9da

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Theorems.hex_8b.hex_e9.Thm_Formalism_IndefR_U2_lift_operators_embedding
import Theorems.hex_6a.hex_72.Thm_Formalism_IndefR_U2_pairing_commutes_lift_operators
import Theorems.hex_cc.hex_93.Thm_Formalism_IndefR_U2_adjoint_closed_lift_operators
import Theorems.hex_59.hex_15.Thm_Formalism_IndefR_U2_goodL_stable
import Theorems.hex_7e.hex_b3.Thm_Formalism_IndefR_U2_good_inf_eigSum_le
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_ea.hex_bd.Thm_Formalism_IndefR_Cx_eigSum_le_comap_semi
import Theorems.hex_40.hex_fe.Thm_Formalism_IndefR_Cx_inj_of_li
import Theorems.hex_74.hex_6a.Thm_Formalism_IndefR_Cx_okOp_opAll
import Theorems.hex_55.hex_0e.Thm_Formalism_IndefR_U2_mem_eigPart
import Theorems.hex_9c.hex_56.Thm_Formalism_L2_Col_eigProj_apply_mem
import Theorems.hex_55.hex_df.Thm_Formalism_L2_Col_eigSum_mono
import Theorems.hex_b8.hex_75.Thm_Formalism_L2_Col_mem_eigAt_of_forall_apply
import Theorems.hex_53.hex_93.Thm_Formalism_L2_Col_sub_eigProj_mem
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff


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
theorem _root_.solution : @ZeroEigenvalueCondition K _ _ _ G _ _ Pl0 I0 Ty T m := by
  intro A3 X s P0 ψ0 P1 ψ1 hW hDec hok hK hJ hH hE j
  have hO : GroupActionMatrices.OkOp (A3.A.fam.L j A3.A.fam.μ0) (A3.liftI j A3.A.fam.μ0).opAll :=
    okOp_opAll (hok.ok2.lifts j A3.A.fam.μ0) (hok.lifts j A3.A.fam.μ0) (hH j A3.A.fam.μ0).1 (hH j A3.A.fam.μ0).2
  have : FiniteDimensional K (A3.fam3.amb3.FL j A3.A.fam.μ0) :=
    Module.Finite.of_basis (A3.A.fam.L j A3.A.fam.μ0).S.basis
  have hinj : Function.Injective (X.jL j A3.A.fam.μ0) :=
    inj_of_li (CxData.bL (A := A3.fam3.amb3) j A3.A.fam.μ0) (X.jL j A3.A.fam.μ0) (hK j A3.A.fam.μ0).1
  have hf : ∀ i v, X.jL j A3.A.fam.μ0 ((A3.liftI j A3.A.fam.μ0).opAll i v) = liftHeckeOperators A3 X j i (X.jL j A3.A.fam.μ0 v) :=
    fun i v => (lift_operators_embedding hK j i v).symm
  have hc3 : Formalism.L2.Col.PairComm (liftHeckeOperators A3 X j) := pairing_commutes_lift_operators hok hK j
  have hD : OrthDecomp (liftHeckeOperators A3 X j) (goodL A3 X P0 ψ0 P1 ψ1 j) (IxL A3 X P0 ψ0 P1 ψ1 j) :=
    hDec _ _ (liftHeckeOperators A3 X j) (goodL A3 X P0 ψ0 P1 ψ1 j) hc3 (adjoint_closed_lift_operators hH hK hJ j)
      (goodL_stable hok hH hK P0 ψ0 P1 ψ1 j)
  have hCL : ∀ c, cxSys A3.A.fam.v0.embedding (eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW j) c →
      c ∈ LiftedL A3 X P0 ψ0 P1 ψ1 hW j := by
    rintro c ⟨x, hx, rfl⟩; exact hx
  have hEq : ∀ c, eigPart (liftHeckeOperators A3 X j) c ⊓ goodL A3 X P0 ψ0 P1 ψ1 j ≤
      Formalism.L2.Col.eigAt (liftHeckeOperators A3 X j) c :=
    fun c y hy => Formalism.L2.Col.mem_eigAt_of_forall_apply (mem_eigPart.mp hy.1)
  have key : ∀ f ∈ BlockGood.goodR (A3.A.fam.L j A3.A.fam.μ0) (A3.A.fam.lvlA P0 ψ0),
      f ∈ X.Zl j A3.A.fam.μ0 ↔ f ∈ Formalism.L2.Col.eigSum (A3.liftI j A3.A.fam.μ0).opAll (eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW j) := by
    intro f hfg
    have hjg : X.jL j A3.A.fam.μ0 f ∈ goodL A3 X P0 ψ0 P1 ψ1 j := Submodule.subset_span ⟨f, hfg, rfl⟩
    have hZl : f ∈ X.Zl j A3.A.fam.μ0 ↔ X.jL j A3.A.fam.μ0 f ∈ (LinearMap.ker (X.θ' j A3.A.fam.μ0))ᗮ := by
      rw [LinearMap.orthogonal_ker]; rfl
    rw [hZl]
    have hLle : (⨆ c ∈ LiftedL A3 X P0 ψ0 P1 ψ1 hW j, eigPart (liftHeckeOperators A3 X j) c ⊓ goodL A3 X P0 ψ0 P1 ψ1 j) ≤
        Formalism.L2.Col.eigSum (liftHeckeOperators A3 X j) (fun c => c ∈ LiftedL A3 X P0 ψ0 P1 ψ1 hW j) :=
      iSup₂_le fun c hc' => (hEq c).trans (Formalism.L2.Col.eigAt_le_eigSum hc')
    constructor
    · intro hk
      have h2 : X.jL j A3.A.fam.μ0 f ∈ (LinearMap.ker (X.θ' j A3.A.fam.μ0))ᗮ ⊓ goodL A3 X P0 ψ0 P1 ψ1 j := ⟨hk, hjg⟩
      rw [hE j] at h2
      have h1 := hLle h2
      have hq1 : X.jL j A3.A.fam.μ0 (f - Formalism.L2.Col.eigProj hO.comm hO.split (eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW j) f) ∈
          Formalism.L2.Col.eigSum (liftHeckeOperators A3 X j) (cxSys A3.A.fam.v0.embedding fun x => ¬ eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW j x) :=
        eigSum_le_comap_semi (X.jL j A3.A.fam.μ0) hf _ (Formalism.L2.Col.sub_eigProj_mem hO.comm hO.split _ f)
      have hq2 : X.jL j A3.A.fam.μ0 (f - Formalism.L2.Col.eigProj hO.comm hO.split (eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW j) f) ∈
          Formalism.L2.Col.eigSum (liftHeckeOperators A3 X j) (fun c => c ∈ LiftedL A3 X P0 ψ0 P1 ψ1 hW j) := by
        have hs := Submodule.sub_mem _ h1 (Formalism.L2.Col.eigSum_mono hCL
          (eigSum_le_comap_semi (X.jL j A3.A.fam.μ0) hf _ (Formalism.L2.Col.eigProj_apply_mem hO.comm hO.split _ f)))
        convert hs using 1
        exact map_sub _ _ _
      have hd : Disjoint (Formalism.L2.Col.eigSum (liftHeckeOperators A3 X j) (fun c => c ∈ LiftedL A3 X P0 ψ0 P1 ψ1 hW j))
          (Formalism.L2.Col.eigSum (liftHeckeOperators A3 X j) (cxSys A3.A.fam.v0.embedding fun x => ¬ eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW j x)) :=
        Formalism.L2.Col.disjoint_eigSum hc3 (by rintro c hcL ⟨x, hx, rfl⟩; exact hx hcL)
      have h0 := (Submodule.disjoint_def.mp hd) _ hq2 hq1
      have h00 : f - Formalism.L2.Col.eigProj hO.comm hO.split (eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW j) f = 0 :=
        hinj (h0.trans (map_zero _).symm)
      rw [sub_eq_zero] at h00
      rw [h00]
      exact Formalism.L2.Col.eigProj_apply_mem hO.comm hO.split _ f
    · intro hC
      have h1 : X.jL j A3.A.fam.μ0 f ∈ Formalism.L2.Col.eigSum (liftHeckeOperators A3 X j) (fun c => c ∈ LiftedL A3 X P0 ψ0 P1 ψ1 hW j) :=
        Formalism.L2.Col.eigSum_mono hCL (eigSum_le_comap_semi (X.jL j A3.A.fam.μ0) hf _ hC)
      have h2 := good_inf_eigSum_le hc3 hD (fun c => c ∈ LiftedL A3 X P0 ψ0 P1 ψ1 hW j) ⟨hjg, h1⟩
      have hle : (⨆ c ∈ {c | c ∈ IxL A3 X P0 ψ0 P1 ψ1 j ∧ c ∈ LiftedL A3 X P0 ψ0 P1 ψ1 hW j},
          eigPart (liftHeckeOperators A3 X j) c ⊓ goodL A3 X P0 ψ0 P1 ψ1 j) ≤
          (LinearMap.ker (X.θ' j A3.A.fam.μ0))ᗮ ⊓ goodL A3 X P0 ψ0 P1 ψ1 j := by
        rw [hE j]
        exact iSup₂_le fun c hc' => le_iSup₂_of_le
          (f := fun c (_ : c ∈ LiftedL A3 X P0 ψ0 P1 ψ1 hW j) => eigPart (liftHeckeOperators A3 X j) c ⊓ goodL A3 X P0 ψ0 P1 ψ1 j)
          c hc'.2 le_rfl
      exact (hle h2).1
  ext u
  exact ((BlockDat.mem_goodPart_iff (A3.A.fam.L j A3.A.fam.μ0) (A3.A.fam.lvlA P0 ψ0) (X.Zl j A3.A.fam.μ0) u).trans
    (key _ ⟨u, rfl⟩)).trans (BlockDat.mem_goodPart_iff (A3.A.fam.L j A3.A.fam.μ0) (A3.A.fam.lvlA P0 ψ0) _ u).symm
end Formalism.IndefR.U2
