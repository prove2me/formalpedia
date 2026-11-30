-- Prove2me | solution 1 for PIW.MassDataColumns.cong_head
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:15:41.829515+00:00
-- url     : https://prove2.me/submissions/b5853ccc-0bba-4fa6-b22c-942d8baa7ea1

import Definitions.hex_20.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
import Definitions.hex_fa.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffBeta
import Theorems.hex_96.hex_b1.Thm_PIW_MassDataColumns_loc_of_InAt
import Theorems.hex_25.hex_12.Thm_PIW_MassDataColumns_kill_of_fix
import Theorems.hex_bf.hex_e2.Thm_PIW_MassDataColumns_vecV_fmat
import Theorems.hex_96.hex_3d.Thm_PIW_MassDataColumns_vecV_incl
import Theorems.hex_68.hex_75.Thm_Formalism_L2_SG_Sub_mem_stabT
import Theorems.hex_d3.hex_29.Thm_MassDataIdxSteps_imA_vecV_sub
import Theorems.hex_9c.hex_99.Thm_PIW_MassDataColumns_unipotent_mem_localStabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X) (x : KvH X u p.1) :
    (∀ a : Fin D.R.rS, MassDataIdxSteps.InModP X p X.B.g
      ((fun b => PI.FinKW.vecV X.B.I p.1 (X.e0 b)) '' {b | b.1 < a.1})
      (((HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J ((xuP X hb u p)⁻¹ *
          ((x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)) : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) *
          xuP X hb u p) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) - 1) *ᵥ
        PI.FinKW.vecV X.B.I p.1 (X.e0 a))) ∧
    MassDataIdxSteps.InModP X p X.B.g (Set.range fun b => PI.FinKW.vecV X.B.I p.1 (X.e0 b))
      (((HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J ((xuP X hb u p)⁻¹ *
          ((x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)) : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) *
          xuP X hb u p) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) - 1) *ᵥ
        PI.FinKW.vecV X.B.I p.1 X.z0) := by
  set A := HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (xuP X hb u p) with hA_def
  set Y := HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J
    ((x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)) : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)
    with hY_def
  have hM : HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J ((xuP X hb u p)⁻¹ *
      ((x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)) : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) *
      xuP X hb u p) = A⁻¹ * Y * A := rfl
  have hAK : A ∈ Kloc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := unipotent_mem_localStabilizer X hb u p
  have hYK : Y ∈ Kloc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := x.2
  have hMK : A⁻¹ * Y * A ∈ Kloc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :=
    mul_mem (mul_mem (inv_mem hAK) hYK) hAK
  have hxH := (x : Hsub (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (frameOf X u)).2
  have hfix : ∀ b, (Y : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ
      ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (tupH (frameOf X u) b) =
      ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (tupH (frameOf X u) b) := by
    intro b
    have := (mem_stabT (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (tupH (frameOf X u)) _).1 hxH b
    exact this
  have hinv : ∀ v, (A : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ v = v →
      ((A⁻¹ : GL (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ v = v := by
    intro v hv
    calc ((A⁻¹ : GL (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ v
        = ((A⁻¹ : GL (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ
            ((A : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ v) := by rw [hv]
      _ = v := by rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  refine ⟨fun a => ?_, ?_⟩
  ·
    set t := ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.eX a)) with ht_def
    have hAt : (A : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ t = t := by
      have h1 := vecV_fmat X hb p (X.xu u) (Formalism.L2.SG.HidaSetting.incl X.B.I (crdOf X.B.I X.ιE X.bas (X.eX a)))
      rw [(X.xu_fix u a).1, vecV_incl] at h1
      exact h1.symm
    have hYt : (Y : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ t = t := by
      have := hfix (Fin.castAdd D.R.rS (Fin.castSucc a))
      rw [tupH, Fin.append_left, F0, Fin.snoc_castSucc] at this
      exact this
    have hMt : ((A⁻¹ * Y * A : GL (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ t = t := by
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAt, hYt, hinv t hAt]
    have hst : PI.FinKW.vecV X.B.I p.1 (X.e0 a) - t ∈ gLam X p := by
      rw [ht_def, ← vecV_incl, ← MassDataIdxSteps.imA_vecV_sub]
      exact loc_of_InAt X p _ (X.basisApprox a).1
    rw [hM]
    exact Submodule.mem_sup_right (kill_of_fix X p _ hMK _ t hMt hst)
  ·
    set t := PI.FinKW.vecV X.B.I p.1 (X.B.I.fmat (X.xu u)⁻¹ *ᵥ
      Formalism.L2.SG.HidaSetting.incl X.B.I (crdOf X.B.I X.ιE X.bas (X.zu u))) with ht_def
    have hz : (A : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ t =
        ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.zu u)) := by
      rw [ht_def, vecV_fmat X hb p, vecV_incl, Matrix.mulVec_mulVec]
      have e1 : PI.MassDataKppVolLemmas.piV X.B.I p.1 (finHA X hb (X.xu u)⁻¹) = (xuP X hb u p)⁻¹ := by
        rw [finHA_inv, map_inv]
      have e2 : (A : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *
          ((HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (PI.MassDataKppVolLemmas.piV X.B.I p.1 (finHA X hb (X.xu u)⁻¹)) :
            GL (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) = 1 := by
        rw [e1]
        show ((A * A⁻¹ : GL (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) = 1
        rw [mul_inv_cancel, Units.val_one]
      rw [e2, Matrix.one_mulVec]
    have hYz : (Y : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ
        ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.zu u)) =
        ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.zu u)) := by
      have := hfix (Fin.castAdd D.R.rS (Fin.last D.R.rS))
      rw [tupH, Fin.append_left, F0, Fin.snoc_last] at this
      exact this
    have hMt : ((A⁻¹ * Y * A : GL (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ t = t := by
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, hYz, ← hz,
        Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    have hst : PI.FinKW.vecV X.B.I p.1 X.z0 - t ∈ gLam X p := by
      have h0 := loc_of_InAt X p _ (X.xu_z u)
      rw [MassDataIdxSteps.imA_vecV_sub] at h0
      have h1 := neg_mem h0
      rw [neg_sub] at h1
      exact h1
    rw [hM]
    exact Submodule.mem_sup_right (kill_of_fix X p _ hMK _ t hMt hst)
end PIW.MassDataColumns
