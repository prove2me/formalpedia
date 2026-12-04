-- Prove2me | solution 1 for GlobalTheory.TwU.LawAll.subBG_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:33:13.253472+00:00
-- url     : https://prove2.me/submissions/2713816b-6e6c-41bd-b354-ad4ce6c7c44f

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {D : D7}
namespace GlobalTheory.TwU.LawAll
theorem _root_.solution {X : Sys p} (E : CEmb X.G) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (fd : FData X D) (j : ℕ)
    (La : X.Lt j) (La' : X.Lt (j + 1)) (v : X.Pl) (s : Fin (X.G.P.n' v)) (a a' : Fin (NN X.G.P.m X.t j))
    (b b' : Fin (NN X.G.P.m X.t (j + 1))) :
    subBG E pos fd j La La' (kapOf X pos j ⟨v, (s, a, b)⟩) (kapOf X pos j ⟨v, (s, a', b')⟩) =
      if IsOddPos s then
        ((fd.frM j La v).map (twG X E v s)) (Fin.cast (rank_eq X j).symm a) (Fin.cast (rank_eq X j).symm a') *
          (((fd.frM (j + 1) La' v)⁻¹).map (twG X E v s)) (Fin.cast (rank_eq X (j + 1)).symm b') (Fin.cast (rank_eq X (j + 1)).symm b)
      else
        ((fd.frM (j + 1) La' v).map (twG X E v s)) (Fin.cast (rank_eq X (j + 1)).symm b) (Fin.cast (rank_eq X (j + 1)).symm b') *
          (((fd.frM j La v)⁻¹).map (twG X E v s)) (Fin.cast (rank_eq X j).symm a') (Fin.cast (rank_eq X j).symm a) := by
  let G : (Σ v : X.Pl, Fin (X.G.P.n' v)) → ℂ_[p] := fun q =>
    if IsOddPos q.2 then
        ((fd.frM j La q.1).map (twG X E q.1 q.2)) (Fin.cast (rank_eq X j).symm a) (Fin.cast (rank_eq X j).symm a') *
          (((fd.frM (j + 1) La' q.1)⁻¹).map (twG X E q.1 q.2)) (Fin.cast (rank_eq X (j + 1)).symm b') (Fin.cast (rank_eq X (j + 1)).symm b)
      else
        ((fd.frM (j + 1) La' q.1).map (twG X E q.1 q.2)) (Fin.cast (rank_eq X (j + 1)).symm b) (Fin.cast (rank_eq X (j + 1)).symm b') *
          (((fd.frM j La q.1)⁻¹).map (twG X E q.1 q.2)) (Fin.cast (rank_eq X j).symm a') (Fin.cast (rank_eq X j).symm a)
  have h1 : subBG E pos fd j La La' (kapOf X pos j ⟨v, (s, a, b)⟩) (kapOf X pos j ⟨v, (s, a', b')⟩) =
      G (pos.symm (pos ⟨v, s⟩)) := by
    unfold subBG
    exact if_pos rfl
  rw [h1]
  exact congrArg G (pos.symm_apply_apply _)
end GlobalTheory.TwU.LawAll
