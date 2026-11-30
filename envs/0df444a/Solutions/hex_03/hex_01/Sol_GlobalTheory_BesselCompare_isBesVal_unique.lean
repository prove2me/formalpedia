-- Prove2me | solution 1 for GlobalTheory.BesselCompare.isBesVal_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:53:44.435106+00:00
-- url     : https://prove2.me/submissions/0e5ee5d9-6e11-4d9e-8801-f3153caea8e9

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_BesselCompare_hA_vec
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_9d.hex_c5.Thm_GlobalTheory_BesselCompare_subOne_iff
import Theorems.hex_cd.hex_9a.Thm_GlobalTheory_BesselCompare_hA_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.BesselCompare
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (b : BesDat A B ι)
    (e f : Fin b.ρ → B.V) (z : B.V) (he : b.e = eMat B e) (hz : b.z = co B z)
    (ef : ∀ i j, B.hD (e i) (f j) = if i = j then 1 else 0) (zf : ∀ i, B.hD z (f i) = 0) (n : GA D B) (v : ℂ)
    (hv : IsBesVal ψ b n v) : v = valOf ψ B e f z b.c n := by
  obtain ⟨a, a', h1, h2, rfl⟩ := hv
  rw [he] at h1 h2
  rw [hz] at h2
  have h1' := fun i => (subOne_iff B e n (e i) (a i)).1 (h1 i)
  have h2' := (subOne_iff B e n z a').1 h2
  unfold valOf
  congr 2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.1 + 1 = b.ρ
  · have : i.succ = Fin.last b.ρ := Fin.ext hi
    rw [this, Fin.snoc_last, h2', hA_add, hA_coeff B e f ef, hA_vec, zf, if_pos hi, Finset.sum_eq_zero]
    · rw [map_zero, zero_add, zero_add]
    · intro j _
      have := j.2
      rw [if_neg (by omega)]
  · have hlt : i.1 + 1 < b.ρ := by have := i.2; omega
    have : i.succ = Fin.castSucc (⟨i.1 + 1, hlt⟩ : Fin b.ρ) := Fin.ext rfl
    rw [this, Fin.snoc_castSucc, h1', hA_add, hA_coeff B e f ef, hA_vec, ef, if_neg hi,
      if_neg (fun h => by have : i.1 + 1 = i.1 := congrArg Fin.val h; omega), Finset.sum_eq_single (⟨i.1 + 1, hlt⟩ : Fin b.ρ)]
    · rw [if_pos rfl, map_zero, zero_add, add_zero]
    · intro j _ hj
      rw [if_neg (fun h => hj (Fin.ext h))]
    · exact fun h => absurd (Finset.mem_univ _) h
end GlobalTheory.BesselCompare
