-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE.det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:09:43.330427+00:00
-- url     : https://prove2.me/submissions/85599711-be24-470b-9c83-17a337170296

import Definitions.hex_2a.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfB
import Definitions.hex_b2.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfE
import Theorems.hex_04.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoE_pdet_ne
import Theorems.hex_56.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoE_eval_pdet
import Theorems.hex_90.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoB_gen_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE
open MvPolynomial
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE
theorem _root_.solution {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n N : ℕ} (sg : K →+* ℂ)
    (φ : Ω →+* ℂ) (hφ : φ.comp (algebraMap K Ω) = sg) (j0 : Fin (N + 1)) (u : Fin (N + 1) → Ω)
    (hu0 : u j0 = 1) (B : Set {j // j ≠ j0}) [Fintype B]
    (hy : IsTranscendenceBasis K (fun b : B => u b.1.1)) (e : Fin n ≃ B)
    (a : {j // j ≠ j0} → B → Ω) (ha : ∀ b : B, a b.1 = Pi.single b 1)
    (t : Fin (n + 1) × Fin (N + 1) → ℂ)
    (ht : ∀ Q : MvPolynomial (Fin (n + 1) × Fin (N + 1)) K, Q ≠ 0 → eval₂ sg t Q ≠ 0)
    (hrel : ∀ i : Fin n, ∑ j, t (i.succ, j) * φ (u j) = 0) :
    (Matrix.of fun i k : Fin n => ∑ j : {j // j ≠ j0}, t (i.succ, j.1) * φ (a j (e k))).det ≠ 0 := by
  classical
  have hcard : Fintype.card B ≤ Fintype.card (Fin n) := (Fintype.card_congr e).symm.le
  let f : Fin n × Fin (N + 1) → Fin (n + 1) × Fin (N + 1) := fun p => (p.1.succ, p.2)
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [f, Prod.mk.injEq, Fin.succ_inj] at h
    rw [h.1, h.2]
  have ht' : ∀ Q : MvPolynomial (Fin n × Fin (N + 1)) K, Q ≠ 0 →
      eval₂ sg (fun p => (fun i j => t (i.succ, j)) p.1 p.2) Q ≠ 0 := by
    intro Q hQ
    have h1 := ht (rename f Q) (by simpa using (rename_injective f hf).ne hQ)
    rwa [eval₂_rename] at h1
  have hgen : ∀ p : MvPolynomial (Fin n × {j // j ≠ j0}) Ω, p ≠ 0 →
      eval₂ φ (fun q => t (q.1.succ, q.2.1)) p ≠ 0 :=
    SCoB.gen_indep (ιB := B) (R := Fin n) sg φ hφ hy j0 u hu0 (fun i j => t (i.succ, j)) ht' hrel hcard
  rw [← eval_pdet e a φ t]
  exact hgen _ (pdet_ne e a ha)
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE
