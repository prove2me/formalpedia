-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.ind_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:51:00.382958+00:00
-- url     : https://prove2.me/submissions/3ce172f5-5e54-46c1-b2cd-5eeba26a8ad0

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_ee.hex_97.Thm_PositivityTheory_Rg_Ming_CoreX_colC
import Theorems.hex_0d.hex_6d.Thm_PositivityTheory_Rg_Ming_CoreX_exists_strictHenselian_absolutely_closed_local_ring
import Theorems.hex_4a.hex_50.Thm_PositivityTheory_Rg_Ming_CoreX_mem_ball_iff
import Theorems.hex_51.hex_14.Thm_PositivityTheory_Rg_Ming_CoreX_mulMr_left
import Theorems.hex_37.hex_50.Thm_PositivityTheory_Rg_Ming_CoreX_mulMr_right
import Theorems.hex_ac.hex_5a.Thm_PositivityTheory_Rg_Ming_CoreX_count
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution [Fintype 𝓀[k]] [DecidableEq 𝓀[k]] {n r j : ℕ} (hjn : j ≤ n) (hjr : j ≤ r) {c ϖ : kˣ}
    (hc : valuation k (c : k) < 1) (hϖ : valuation k (ϖ : k) < 1)
    (hU : ∀ y : 𝒪[k], valuation k (y : k) ≤ valuation k (ϖ : k) ↔ IsLocalRing.residue 𝒪[k] y = 0)
    (L : 𝓀[k] → 𝒪[k]) (hL : ∀ z, IsLocalRing.residue 𝒪[k] (L z) = z)
    (x : Matrix (Fin n) (Fin r) k) (hrk : x.rank ≤ j) :
    (ballM c (idem k r n j)).indicator (fun _ => (1 : ℂ)) x =
      ∑ ρ : Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k],
        (ballM c (idem k r n j)).indicator (fun _ => (1 : ℂ)) (x * Mr j ((ϖ : k)⁻¹) c L ρ) := by
  classical
  have hLeq : ∀ ρ, Lc hjr c (x * Mr j ((ϖ : k)⁻¹) c L ρ) ↔ Lc hjr c x := by
    intro ρ
    refine forall_congr' fun i => forall_congr' fun a => ?_
    have e := mulMr_left hjr ((ϖ : k)⁻¹) (c : k) L ρ x i a
    first | rw [e] | erw [e] | (simp only [Matrix.mul_apply] at e ⊢; rw [e])
  simp only [Set.indicator_apply, mem_ball_iff hjr, hLeq]
  by_cases hx : Lc hjr c x
  · obtain ⟨T, hT⟩ := exists_strictHenselian_absolutely_closed_local_ring hjn hjr hc hx hrk
    have h1 : (∀ i (l : Fin r), j ≤ l.val → valuation k (x i l) ≤ valuation k (c : k)) ↔
        ∀ a (l : Fin r), j ≤ l.val → valuation k (T a l) ≤ valuation k (c : k) := by
      constructor
      · intro h a l hl
        exact (colC hjn hjr hc hx (fun a => T a l) _).1 (fun i => by rw [← hT]; exact h i l hl) a
      · intro h i l hl
        rw [hT]; exact (colC hjn hjr hc hx (fun a => T a l) _).2 (fun a => h a l hl) i
    have ev : ∀ y : k, valuation k ((ϖ : k)⁻¹ * y) ≤ valuation k (c : k) ↔
        valuation k y ≤ valuation k (c : k) * valuation k (ϖ : k) := by
      intro y
      rw [Valuation.map_mul, map_inv₀, inv_mul_eq_div, div_le_iff₀ (zero_lt_iff.2 (by simp))]
    have h2 : ∀ ρ : Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k],
        (∀ i (l : Fin r), j ≤ l.val → valuation k ((x * Mr j ((ϖ : k)⁻¹) c L ρ) i l) ≤ valuation k (c : k)) ↔
        ∀ a (l : {l : Fin r // j ≤ l.val}),
          valuation k ((c : k) * L (ρ a l) + T a l) ≤ valuation k (c : k) * valuation k (ϖ : k) := by
      intro ρ
      have e : ∀ i (l : Fin r) (hl : j ≤ l.val), (x * Mr j ((ϖ : k)⁻¹) c L ρ) i l =
          (ϖ : k)⁻¹ * ∑ a, ((c : k) * L (ρ a ⟨l, hl⟩) + T a l) * x i (Fin.castLE hjr a) := by
        intro i l hl
        rw [mulMr_right hjr _ _ _ _ _ _ _ hl, hT i l, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        ring
      constructor
      · intro h a l
        exact (colC hjn hjr hc hx (fun a => (c : k) * L (ρ a l) + T a l) _).1
          (fun i => by rw [← ev, ← e i l l.2]; exact h i l l.2) a
      · intro h i l hl
        rw [e i l hl, ev]
        exact (colC hjn hjr hc hx (fun a => (c : k) * L (ρ a ⟨l, hl⟩) + T a l) _).2 (fun a => h a ⟨l, hl⟩) i
    simp only [hx, true_and, h1, h2]
    refine (count (c := c) hϖ hU L hL T).symm.trans (Finset.sum_congr rfl fun ρ _ => ?_)
    have hx' := (hLeq ρ).2 hx
    split_ifs with hp hq hq
    · rfl
    · exact absurd ⟨hx', hp⟩ hq
    · exact absurd hq.2 hp
    · rfl
  · rw [if_neg (fun h => hx h.1)]
    symm
    apply Finset.sum_eq_zero
    intro ρ _
    rw [if_neg]
    intro h
    exact hx ((hLeq ρ).1 h.1)
end PositivityTheory.Rg.Ming.CoreX
