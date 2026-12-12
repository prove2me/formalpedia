-- Prove2me | solution 1 for MechanismStoppingDualityCore.weitzman_nonanticipating_cost_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:09:47.194591+00:00
-- url     : https://prove2.me/submissions/0649e806-0770-4da1-a4d3-d3b32eefe31f

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
import Theorems.hex_77.hex_67.Thm_MechanismStoppingDualityCore_qAdd_congr
import Theorems.hex_ea.hex_7e.Thm_MechanismStoppingDualityCore_qEq_refl
import Theorems.hex_1e.hex_65.Thm_MechanismStoppingDualityCore_qEq_symm
import Theorems.hex_c7.hex_30.Thm_MechanismStoppingDualityCore_qEq_trans
import Theorems.hex_48.hex_eb.Thm_MechanismStoppingDualityCore_qMul_add
import Theorems.hex_a5.hex_d3.Thm_MechanismStoppingDualityCore_qMul_assoc
import Theorems.hex_d4.hex_53.Thm_MechanismStoppingDualityCore_qMul_congr
import Theorems.hex_a8.hex_ae.Thm_MechanismStoppingDualityCore_qMul_one_left
import Theorems.hex_b0.hex_68.Thm_MechanismStoppingDualityCore_qSub_congr
import Theorems.hex_2f.hex_c5.Thm_MechanismStoppingDualityCore_qSumFin_add
import Theorems.hex_5e.hex_9b.Thm_MechanismStoppingDualityCore_qSumFin_congr
import Theorems.hex_36.hex_60.Thm_MechanismStoppingDualityCore_qSumFin_mul_left
import Theorems.hex_6e.hex_22.Thm_MechanismStoppingDualityCore_qSumFin_mul_right
import Theorems.hex_52.hex_f6.Thm_MechanismStoppingDualityCore_weitzman_box_identity

open MechanismStoppingDualityCore

theorem solution (dist : List (RatQ × RatQ))
    (σ c wOpen : RatQ)
    (hMass : qEq (distMass dist) qOne)
    (hFairCap : qEq (qSumFin (fun k => qMul (distProb dist k) (qPosPart (qSub (distVal dist k) σ))) dist.length) c) :
    qEq (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) c) dist.length)
        (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) (qPosPart (qSub (distVal dist k) σ))) dist.length)
    ∧ qEq (qSumFin (fun k => qMul (distProb dist k) (kappa (distVal dist k) σ)) dist.length)
          (qSub (qSumFin (fun k => qMul (distProb dist k) (distVal dist k)) dist.length) c) := by
  let m := dist.length
  have h1 : qEq (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) c) m) (qMul wOpen c) := by
    have hAssoc : qEq (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) c) m)
                      (qSumFin (fun k => qMul wOpen (qMul (distProb dist k) c)) m) :=
      qSumFin_congr m (fun k _ => qMul_assoc wOpen (distProb dist k) c)
    apply qEq_trans hAssoc
    apply qEq_trans (qSumFin_mul_left wOpen (fun k => qMul (distProb dist k) c) m)
    apply qMul_congr (qEq_refl wOpen)
    apply qEq_trans (qSumFin_mul_right (distProb dist) c m)
    exact qEq_trans (qMul_congr hMass (qEq_refl c)) (qMul_one_left c)
  have h2 : qEq (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) (qPosPart (qSub (distVal dist k) σ))) m)
                (qMul wOpen c) := by
    have hAssoc : qEq (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) (qPosPart (qSub (distVal dist k) σ))) m)
                      (qSumFin (fun k => qMul wOpen (qMul (distProb dist k) (qPosPart (qSub (distVal dist k) σ)))) m) :=
      qSumFin_congr m (fun k _ => qMul_assoc wOpen (distProb dist k) _)
    apply qEq_trans hAssoc
    apply qEq_trans (qSumFin_mul_left wOpen _ m)
    exact qMul_congr (qEq_refl wOpen) hFairCap
  have h3 : qEq (qSumFin (fun k => qMul (distProb dist k) (kappa (distVal dist k) σ)) m)
                (qSub (qSumFin (fun k => qMul (distProb dist k) (distVal dist k)) m) c) := by
    have hSumV : qEq (qSumFin (fun k => qMul (distProb dist k) (distVal dist k)) m)
                     (qAdd (qSumFin (fun k => qMul (distProb dist k) (kappa (distVal dist k) σ)) m)
                           (qSumFin (fun k => qMul (distProb dist k) (qPosPart (qSub (distVal dist k) σ))) m)) := by
      have hTerm :
          qEq (qSumFin (fun k => qMul (distProb dist k) (distVal dist k)) m)
              (qSumFin (fun k => qAdd (qMul (distProb dist k) (kappa (distVal dist k) σ))
                                      (qMul (distProb dist k) (qPosPart (qSub (distVal dist k) σ)))) m) :=
        qSumFin_congr m (fun k _ =>
          qEq_trans (qMul_congr (qEq_refl (distProb dist k)) (weitzman_box_identity (distVal dist k) σ))
                    (qMul_add (distProb dist k) (kappa (distVal dist k) σ)
                              (qPosPart (qSub (distVal dist k) σ))))
      exact qEq_trans hTerm (qSumFin_add _ _ m)
    have hSumVC := qEq_trans hSumV (qAdd_congr (qEq_refl _) hFairCap)
    apply qEq_symm
    apply qEq_trans (qSub_congr hSumVC (qEq_refl c))
    simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]; grind
  exact ⟨qEq_trans h1 (qEq_symm h2), h3⟩
