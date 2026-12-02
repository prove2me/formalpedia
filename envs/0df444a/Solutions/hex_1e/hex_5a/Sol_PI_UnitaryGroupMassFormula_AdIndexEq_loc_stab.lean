-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AdIndexEq.loc_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:37:42.023941+00:00
-- url     : https://prove2.me/submissions/e8d14094-3732-42ee-958c-a711f8471e60

import Definitions.hex_e4.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_LiftMatMapSame
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f6.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Reduce
import Theorems.hex_a4.hex_df.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_cancel_nat
import Theorems.hex_e0.hex_ee.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_vecV_nsmul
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped TensorProduct
open Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.AdIndexEq
theorem _root_.solution (I : AutInst) (v : HeightOneSpectrum (𝓞 I.F))
    (Mx : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F)) {N : ℕ}
    (hv : Valued.v ((N : v.adicCompletion I.F)) = 1)
    (hM : ∀ w ∈ I.Lf, N • (Mx *ᵥ w) ∈ I.Lf) (z : Fin I.n → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv I.F v ⊗[I.F] I.E)
    (hz : z ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E))) :
    Mx.map (PI.FinKW.psiV I v).toRingHom *ᵥ z ∈ Formalism.L2.SG.Sub.latLoc v (I.L : Set (Fin I.n → I.E)) := by
  obtain ⟨w, hwv, hww⟩ := PI.FinKW.local_vector_lift I v z
  have hw : w ∈ I.Lf := PI.FinKW.memLocFrom_of PI.FinKW.local_vector_injective I w (fun u => by
    by_cases hu : u = v
    · subst hu
      rwa [hwv]
    · rw [hww u hu]
      exact zero_mem _)
  have h1 := PI.FinKW.LocTo.mem_local_lattice_iff I _ (hM w hw) v
  rw [vecV_nsmul, vecV_mulVec', hwv] at h1
  exact cancel_nat v hv _ h1
end PI.UnitaryGroupMassFormula.AdIndexEq
