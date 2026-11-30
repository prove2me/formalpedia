-- Prove2me | solution 1 for P2M_GlobalTheory_WachTie_coord_comm_____16f95e798118
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:09:21.98328+00:00
-- url     : https://prove2.me/submissions/f752880f-f1ae-481f-9e90-243d95838e44

import Mathlib
import Definitions.hex_6b.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MapCSmulMulVec
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordApply
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulVecSmul
import Theorems.hex_89.hex_93.Thm_GlobalTheory_WachTie_sum_mulVec_smul
import Theorems.hex_88.hex_39.Thm_P2M_GlobalTheory_WachTie_isUnit___E_18535ce9da07
import Theorems.hex_89.hex_eb.Thm_GlobalTheory_WachTie_coord_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.NB GlobalTheory.CycFr GlobalTheory.WachTie
open GlobalTheory GlobalTheory.WachTie
namespace GlobalTheory.WachTie
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n) {l : ℕ} (R : Fr l O) (j : O⟦X⟧ →ₐ[O] O⟦X⟧) (jE : (ZMod n → R.EE) →ₐ[O] W.EE) (T : LocLat G Qp LL O) {r : ℕ} (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T)), FrTie W R j → EETie W R j jE → (∀ k, (b k : W.DD T) ∈ W.NΔ T) → ∀ S : Sys R n r, (∀ k, W.γD T W.gam (b k : W.DD T) = ∑ m, (fun i => j (S.G i m k) : LetA O n) • (b m : W.DD T)) → (∀ k, (fun _ => j R.E : LetA O n) ^ S.M • W.φD T (b k : W.DD T) = ∑ m, (fun i => j (S.Φ i m k) : LetA O n) • (b m : W.DD T)) → (∀ x, coord W R jE T (fun k => (b k : W.DD T)) (S.φD x) = W.φD T (coord W R jE T (fun k => (b k : W.DD T)) x)) ∧ ∀ x, coord W R jE T (fun k => (b k : W.DD T)) (S.γD x) = W.γD T W.gam (coord W R jE T (fun k => (b k : W.DD T)) x) := by
  intro G _ _ Qp K₀ K _ _ _ _ _ _ _ B BdR _ _ _ _ _ _ _ _ _ _ _ PD LL O _ _ _ _ _ v n W l R j jE T r b
    _ hE _ S hγ hφ
  obtain ⟨hext, -, -, hφE, hγE⟩ := hE
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [coord_apply, coord_apply, map_sum]
    refine (sum_mulVec_smul jE (fun k => (b k : W.DD T))
      (fun i => Ring.inverse (R.ι R.E) ^ S.M • (S.Φ i).map R.ι)
      (fun i k => R.φE (x (i - 1) k))).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [W.φD_smul, ← hφE]
    congr 1
    have h1 : ∀ m, jE (fun i => (Ring.inverse (R.ι R.E) ^ S.M • (S.Φ i).map R.ι) m k) =
        jE (fun _ => Ring.inverse (R.ι R.E)) ^ S.M *
          algebraMap (LetA O n) W.EE (fun i => j (S.Φ i m k)) := by
      intro m
      rw [← hext, ← map_pow, ← map_mul]
      rfl
    have h2 : jE (fun _ => Ring.inverse (R.ι R.E)) *
        algebraMap (LetA O n) W.EE (fun _ => j R.E) = 1 := by
      rw [← hext (fun _ => R.E), ← map_mul, ← map_one jE]
      congr 1
      funext i
      exact Ring.inverse_mul_cancel _ (isUnit_ι_E R)
    simp only [h1, mul_smul, algebraMap_smul]
    rw [← Finset.smul_sum, ← hφ, ← algebraMap_smul W.EE ((fun _ => j R.E : LetA O n) ^ S.M),
      smul_smul, map_pow, ← mul_pow, h2, one_pow,
      one_smul]
  · rw [coord_apply, coord_apply, map_sum]
    refine (sum_mulVec_smul jE (fun k => (b k : W.DD T))
      (fun i => (S.G i).map R.ι) (fun i k => R.γE (x i k))).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [W.γD_smul, ← hγE, hγ]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← algebraMap_smul W.EE (fun i => j (S.G i m k) : LetA O n), ← hext]
    rfl
end GlobalTheory.WachTie
