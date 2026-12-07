-- Prove2me | solution 1 for GlobalTheory.KapLat.X_nonempty_of_N_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:54.529483+00:00
-- url     : https://prove2.me/submissions/315c52ab-286c-485e-adc0-0e9217e560c3

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_b1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedIntegralUnitEqNormUnramifiedStatement
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeOrthogonalUnitNormExtensionStatement
import Definitions.hex_34.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianModelOfOrthonormalBasisStatement
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModelOfSelfDualLatticeCountNeZero
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapLat
namespace GlobalTheory.KapLat
theorem _root_.solution {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K) (x : B.A) (hN : B.N x ≠ 0) :
    (B.X x).Nonempty := by
  by_contra hX
  rw [Set.not_nonempty_iff_eq_empty] at hX
  apply hN
  haveI : IsEmpty (GlobalTheory.UnitLemma.Orb K.O B.T (B.X x)) :=
    ⟨fun o => by
      induction o using Quot.ind with
      | mk L => exact Set.eq_empty_iff_forall_notMem.1 hX L.1 L.2⟩
  unfold GlobalTheory.UnitLemma.InvAlg.N GlobalTheory.UnitLemma.orbSum
  exact finsum_of_isEmpty _
end GlobalTheory.KapLat
