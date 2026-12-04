-- Prove2me | solution 1 for GlobalTheory.WachMap.red_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:55:22.804505+00:00
-- url     : https://prove2.me/submissions/c9e8ef54-8842-4061-9867-7bbcfb2a8be7

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionComm
import Theorems.hex_8d.hex_b4.Thm_GlobalTheory_WachMap_coeff_comm
import Theorems.hex_25.hex_a9.Thm_GlobalTheory_WachMap_mul_eq_of_inc
import Theorems.hex_3a.hex_28.Thm_GlobalTheory_WachMap_phiD_smul
import Theorems.hex_86.hex_d3.Thm_GlobalTheory_WachMap_map_smul_letA
import Theorems.hex_cb.hex_93.Thm_Formalism_CohomologicalDescent_FrobeniusPeriodChange_frobenius_on_pi0Subst_holds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachMap
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {L O : Type} [Field L] [Algebra Qp L]
    [CommRing O] [Algebra O L] [TopologicalSpace L] {v : AddValuation L (WithTop ℚ)} {f : ℕ}
    (W : LocWach PD L O v f)
variable {T T' : LocLat G Qp L O} {n n' : ℕ}
  (b : Module.Basis (Fin n) (LetA O f) ↥(W.N T)) (b' : Module.Basis (Fin n') (LetA O f) ↥(W.N T'))
  {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O]
variable {F : Type} [Field F] [Algebra ℤ_[l] F] [CharP F l] (red : O →+* F)
namespace GlobalTheory.WachMap
theorem _root_.solution (hl : l ≠ 2) (hred : ∀ z : ℤ_[l], red (algebraMap ℤ_[l] O z) = algebraMap ℤ_[l] F z)
    (hφ : ∀ a, W.φ₀ a = phi l O a) (g : LatHom T.L T'.L) (P : ZMod f → Mx O⟦X⟧ n n) (P' : ZMod f → Mx O⟦X⟧ n' n')
    (A : ZMod f → Mx O⟦X⟧ n' n)
    (hP : ∀ k, W.φD T (b k : W.DD T) = ∑ m, (fun i => inc l O (P i m k) : LetA O f) • (b m : W.DD T))
    (hP' : ∀ k, W.φD T' (b' k : W.DD T') = ∑ m, (fun i => inc l O (P' i m k) : LetA O f) • (b' m : W.DD T'))
    (hA : ∀ k, W.map g (b k : W.DD T) = ∑ m, (fun i => inc l O (A i m k) : LetA O f) • (b' m : W.DD T'))
    (i : ZMod f) :
    (P' i).map (PowerSeries.map red) * ((A (i - 1)).map (PowerSeries.map red)).map (frob0 l) =
      (A i).map (PowerSeries.map red) * (P i).map (PowerSeries.map red) := by
  classical
  have hc := fun j k => coeff_comm (fun k => (b k : W.DD T)) b'
    (W.map g).toAddMonoidHom (W.φD T).toAddMonoidHom (W.φD T').toAddMonoidHom (letφ W.φ₀)
    (fun a x => map_smul_letA W g a x) (fun a x => phiD_smul W T' a x) (fun x => W.map_φ g x)
    (fun m k => (fun i => inc l O (P i m k) : LetA O f)) (fun m k => (fun i => inc l O (P' i m k) : LetA O f))
    (fun m k => (fun i => inc l O (A i m k) : LetA O f)) hP hP' hA j k
  have hred' : ∀ y : O⟦X⟧, (∃ y', phi l O (inc l O y) = inc l O y') ∧
      ∀ y', phi l O (inc l O y) = inc l O y' → PowerSeries.map red y' = frob0 l (PowerSeries.map red y) :=
    frobenius_on_pi0Subst_holds l O F red hl hred
  let Y : Mx O⟦X⟧ n' n := fun m k => Classical.choose (hred' (A (i - 1) m k)).1
  have hY : ∀ m k, phi l O (inc l O (A (i - 1) m k)) = inc l O (Y m k) := fun m k =>
    Classical.choose_spec (hred' (A (i - 1) m k)).1
  have hi : ∀ j k, ∑ m, inc l O (P i m k) * inc l O (A i j m) = ∑ m, inc l O (Y m k) * inc l O (P' i j m) := by
    intro j k
    have e := congrFun (hc j k) i
    rw [Finset.sum_apply, Finset.sum_apply] at e
    refine e.trans (Finset.sum_congr rfl fun m _ => ?_)
    show W.φ₀ (inc l O (A (i - 1) m k)) * inc l O (P' i j m) = _
    rw [hφ, hY m k]
  have hM : P' i * Y = A i * P i := mul_eq_of_inc hl (P i) (P' i) (A i) Y hi
  have hYr : Y.map (PowerSeries.map red) = ((A (i - 1)).map (PowerSeries.map red)).map (frob0 l) := by
    refine Matrix.ext fun m k => ?_
    exact (hred' (A (i - 1) m k)).2 _ (hY m k)
  rw [← hYr, ← Matrix.map_mul, hM, Matrix.map_mul]
end GlobalTheory.WachMap
