-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AdIndexEq.stab_iff_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:55:58.59705+00:00
-- url     : https://prove2.me/submissions/15e820a9-5521-47bd-848f-72427444d3f8

import Definitions.hex_e4.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Commensurated
import Definitions.hex_9a.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_AdelicLatticeToLocalLattices
import Definitions.hex_68.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_LocFrom
import Definitions.hex_3e.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_LocInj
import Definitions.hex_13.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_LocLift
import Definitions.hex_83.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_CompactLocalGlobal
import Theorems.hex_cb.hex_9c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_matV_coe
import Theorems.hex_11.hex_2d.Thm_P2M_PI_UnitaryGroupMassFormula_AdIndexEq_vecV_mulVec__99e27bdd9d7c
import Theorems.hex_da.hex_3a.Thm_PI_FinKW_LocTo_mem_local_lattice_iff
import Theorems.hex_63.hex_e8.Thm_PI_FinKW_local_vector_injective
import Theorems.hex_28.hex_3c.Thm_PI_FinKW_local_vector_lift
import Theorems.hex_6f.hex_e0.Thm_PI_FinKW_memLocFrom_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.AdIndexEq
theorem _root_.solution (I : AutInst) (g : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) :
    g ∈ Formalism.UG.stabGL I.Lf ↔ ∀ v, matV I v g ∈ Kv I v := by
  have hL : ∀ x, x ∈ I.Lf ↔
      ∀ v, PI.FinKW.vecV I v x ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)) :=
    fun x => ⟨PI.FinKW.LocTo.mem_local_lattice_iff I x, PI.FinKW.memLocFrom_of PI.FinKW.local_vector_injective I x⟩
  constructor
  · intro hst v y
    obtain ⟨x, hxv, hxw⟩ := PI.FinKW.local_vector_lift I v y
    have ex : x ∈ I.Lf ↔ y ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)) := by
      rw [hL x]
      constructor
      · intro H
        have := H v
        rwa [hxv] at this
      · intro H w
        by_cases hw : w = v
        · subst hw
          rwa [hxv]
        · rw [hxw w hw]
          exact zero_mem _
    have egx : (g : Matrix _ _ _) *ᵥ x ∈ I.Lf ↔
        ((matV I v g : GL (Fin I.n) _) : Matrix _ _ _) *ᵥ y ∈
          Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)) := by
      rw [hL, matV_coe]
      constructor
      · intro H
        have := H v
        rwa [vecV_mulVec', hxv] at this
      · intro H w
        rw [vecV_mulVec']
        by_cases hw : w = v
        · subst hw
          rwa [hxv]
        · rw [hxw w hw, Matrix.mulVec_zero]
          exact zero_mem _
    exact ex.symm.trans ((hst x).trans egx)
  · intro hK x
    show x ∈ I.Lf ↔ (g : Matrix _ _ _) *ᵥ x ∈ I.Lf
    rw [hL x, hL ((g : Matrix _ _ _) *ᵥ x)]
    refine forall_congr' fun v => ?_
    rw [vecV_mulVec', ← matV_coe]
    exact hK v (PI.FinKW.vecV I v x)
end PI.UnitaryGroupMassFormula.AdIndexEq
