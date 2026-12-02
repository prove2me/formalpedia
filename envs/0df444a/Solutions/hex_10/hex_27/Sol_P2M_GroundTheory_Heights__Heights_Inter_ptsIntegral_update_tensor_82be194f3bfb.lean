-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_update_tensor_82be194f3bfb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:02:16.151407+00:00
-- url     : https://prove2.me/submissions/5dfd0805-e386-4f70-a61a-c3b817f1e3ce

import Mathlib
import Definitions.hex_82.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedE
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5c.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NoCommonComponentCoordinatesPlane
import Definitions.hex_7d.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDeSlotAdd
import Theorems.hex_15.hex_7f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_ptsIntegral_eq_mInt__6df43e64201d
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_3f.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brIntegrable
import Theorems.hex_8f.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_anLogRes
import Theorems.hex_87.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_germ_of_eqOn
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
import Theorems.hex_3f.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_locDens_cons_congr
import Theorems.hex_48.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mInt_congr
import Theorems.hex_16.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOf_cons
import Theorems.hex_ca.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resBridge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter
theorem _root_.solution (hE : ResExistsStatement) {P : Ideal (MRing ι)} {e : ℕ}
    (hP : IsArithVar P (e + 1)) {L : Fin e → HermLine ι} (j : Fin e) {M N A : HermLine ι}
    {s : MRing ι} (hL : ∀ i, IsSmoothHerm (L i)) (hM : IsSmoothHerm M) (hN : IsSmoothHerm N)
    (hA : IsSmoothHerm A) (hs : IsSectionOn P A s) :
    ptsIntegral P (pot (Function.update L j (M.tensor N))) (logNorm A s) =
      ptsIntegral P (pot (Function.update L j M)) (logNorm A s) +
        ptsIntegral P (pot (Function.update L j N)) (logNorm A s) := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by have := j.pos; omega⟩
  obtain ⟨J, ⟨R⟩⟩ := exists_anLogRes hE hP
  set T : Fin m → HermLine ι := fun i => L (Equiv.swap 0 j i.succ) with hT
  have hT' : ∀ i, IsSmoothHerm (T i) := fun i => hL _
  have hU : ∀ X : HermLine ι, IsSmoothHerm X → ∀ i, IsSmoothHerm (Function.update L j X i) := by
    intro X hX i
    rcases eq_or_ne i j with rfl | h
    · simpa using hX
    · rw [Function.update_of_ne h]
      exact hL i
  have hC : ∀ X : HermLine ι, IsSmoothHerm X →
      ∀ i, IsSmoothHerm ((Fin.cons X T : Fin (m + 1) → HermLine ι) i) :=
    fun X hX i => Fin.cases hX hT' i
  have key : ∀ X : HermLine ι, IsSmoothHerm X →
      ptsIntegral P (pot (Function.update L j X)) (logNorm A s) =
        mInt R.A (Fin.cons (potOf R X) fun i => potOf R (T i))
          (fun x => logNorm A s (R.lift x x)) := by
    intro X hX
    rw [ptsIntegral_eq_mInt' hE resBridge R hP (hU X hX) hA hs, ← potOf_cons R X T,
      ← mIntSymm R.A (fun i => potOf R (Function.update L j X i)) (Equiv.swap 0 j)]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · have hne : Equiv.swap 0 j i.succ ≠ j := by
        intro h
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact Fin.succ_ne_zero _ h
      simp only [Function.comp_apply, Fin.cons_succ, hT, Function.update_of_ne hne]
  rw [key _ (isSmoothHerm_tensor hM hN), key M hM, key N hN]
  have hΦ : ∀ i, IsPotential R.A (potOf R (T i)) := fun i => isPotential_potOf R (hT' i)
  have hPM := isPotential_potOf R hM
  have hPN := isPotential_potOf R hN
  have e1 : mInt R.A (Fin.cons (potOf R (M.tensor N)) fun i => potOf R (T i))
      (fun x => logNorm A s (R.lift x x)) =
      mInt R.A (Fin.cons (potOf R M + potOf R N) fun i => potOf R (T i))
        (fun x => logNorm A s (R.lift x x)) := by
    refine ReciprocityTheory.ChartRestriction.G.Geo.mInt_congr _ (locDens_cons_congr _ _ fun j y hy =>
      germ_of_eqOn R (fun x z hz => ?_) j y hy) fun _ => rfl
    have hm := (R.mem x z hz).1
    show Real.log (M.h (R.lift x z) * N.h (R.lift x z)) =
      Real.log (M.h (R.lift x z)) + Real.log (N.h (R.lift x z))
    exact Real.log_mul (M.pos _ hm).ne' (N.pos _ hm).ne'
  have hI : ∀ X : HermLine ι, IsSmoothHerm X →
      MIntegrable R.A (Fin.cons (potOf R X) fun i => potOf R (T i))
        (fun x => logNorm A s (R.lift x x)) := by
    intro X hX
    rw [← potOf_cons R X T]
    exact brIntegrable R _ A s hP (hC X hX) hA hs
  rw [e1]
  exact mIntAdd R.A _ _ _ hPM hPN hΦ _ (hI M hM) (hI N hN)
end GroundTheory.Heights₂.Heights.Inter
