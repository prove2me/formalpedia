-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__c3sub_Qn_le_e95da167a4c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:27:27.1563+00:00
-- url     : https://prove2.me/submissions/7bbe3b24-8aee-4074-824e-8dc797d506c1

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Theorems.hex_b2.hex_e2.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_sigma_971fb2977ada
import Theorems.hex_57.hex_43.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_Bs_le_694d4373c2d0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical
namespace Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Count
end Count
section Lat
variable (D : D7)
private theorem le_of_isPrimitiveSub {M L : LatticeW D} (h : IsPrimitiveSub M L) : M ≤ L := by
  unfold IsPrimitiveSub at h
  exact h.1
end Lat
section Num
end Num
section Main
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
end Main
section Inv
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
end Inv
section Mean
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
end Mean
end Formalism.MainNotions.BridgeLemma₂
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (L0 : LatticeW D)
    (hP : ∀ M : LatticeW D, M ≤ L0 →
      Module.Finite (𝓞 D.host.E) M ∧ Module.Projective (𝓞 D.host.E) M ∧ finrank (𝓞 D.host.E) M ≤ D.R.k)
    (s : ℕ) (n : Fin 4 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (((latticeQuadruples D L0 s n).encard : ℕ∞) : ℝ≥0∞) ≤
      ((cntPrim (D.sp.X 0).hT L0 (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞) *
        (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) := by
  classical
  have hW : ∀ M' : LatticeW D, M' ≤ L0 →
      ((({w : LatticeW D × LatticeW D | w.1 ∈ sublatticesAtLevel D M' (n 2) ∧ w.2 ∈ sublatticesAtLevel D M' (n 3)}).encard : ℕ∞) : ℝ≥0∞)
        ≤ levelWeight D (n 2) * levelWeight D (n 3) := by
    intro M' hM'
    calc ((({w : LatticeW D × LatticeW D | w.1 ∈ sublatticesAtLevel D M' (n 2) ∧ w.2 ∈ sublatticesAtLevel D M' (n 3)}).encard : ℕ∞) : ℝ≥0∞)
        ≤ (((sublatticesAtLevel D M' (n 2)).encard : ℕ∞) : ℝ≥0∞) * levelWeight D (n 3) :=
          c3sub_encard_sigma (sublatticesAtLevel D M' (n 2)) (fun _ => sublatticesAtLevel D M' (n 3)) _
            (fun _ _ => c3sub_Bs_le D M' (hP M' hM') (n 3) (hn 3))
      _ ≤ levelWeight D (n 2) * levelWeight D (n 3) :=
          mul_le_mul_of_nonneg_right (c3sub_Bs_le D M' (hP M' hM') (n 2) (hn 2)) zero_le
  have hT : ∀ M : LatticeW D, M ≤ L0 →
      ((({t : LatticeW D × LatticeW D × LatticeW D | t.1 ∈ sublatticesAtLevel D M (n 1) ∧
          t.2 ∈ {w : LatticeW D × LatticeW D | w.1 ∈ sublatticesAtLevel D t.1 (n 2) ∧ w.2 ∈ sublatticesAtLevel D t.1 (n 3)}}).encard : ℕ∞) : ℝ≥0∞)
        ≤ levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3)) := by
    intro M hM
    calc ((({t : LatticeW D × LatticeW D × LatticeW D | t.1 ∈ sublatticesAtLevel D M (n 1) ∧
          t.2 ∈ {w : LatticeW D × LatticeW D | w.1 ∈ sublatticesAtLevel D t.1 (n 2) ∧ w.2 ∈ sublatticesAtLevel D t.1 (n 3)}}).encard : ℕ∞) : ℝ≥0∞)
        ≤ (((sublatticesAtLevel D M (n 1)).encard : ℕ∞) : ℝ≥0∞) * (levelWeight D (n 2) * levelWeight D (n 3)) :=
          c3sub_encard_sigma (sublatticesAtLevel D M (n 1))
            (fun M' => {w : LatticeW D × LatticeW D | w.1 ∈ sublatticesAtLevel D M' (n 2) ∧ w.2 ∈ sublatticesAtLevel D M' (n 3)}) _
            (fun M' hM' => hW M' (le_trans hM'.1 hM))
      _ ≤ levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3)) :=
          mul_le_mul_of_nonneg_right (c3sub_Bs_le D M (hP M hM) (n 1) (hn 1)) zero_le
  have hle : ∀ M ∈ PrimSubs (D.sp.X 0).hT L0 (D.R.k - s) (n 0), M ≤ L0 := by
    intro M hM
    exact le_of_isPrimitiveSub D hM.1
  calc (((latticeQuadruples D L0 s n).encard : ℕ∞) : ℝ≥0∞)
      ≤ (((PrimSubs (D.sp.X 0).hT L0 (D.R.k - s) (n 0)).encard : ℕ∞) : ℝ≥0∞) *
          (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) :=
        c3sub_encard_sigma _ (fun M => {t : LatticeW D × LatticeW D × LatticeW D | t.1 ∈ sublatticesAtLevel D M (n 1) ∧
          t.2 ∈ {w : LatticeW D × LatticeW D | w.1 ∈ sublatticesAtLevel D t.1 (n 2) ∧ w.2 ∈ sublatticesAtLevel D t.1 (n 3)}}) _
          (fun M hM => hT M (hle M hM))
    _ = ((cntPrim (D.sp.X 0).hT L0 (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞) *
          (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) := by
        unfold cntPrim
        rfl
end Formalism.MainNotions.BridgeLemma₂
