-- Prove2me | solution 1 for ShortWDRODual.IP.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:04.647393+00:00
-- url     : https://prove2.me/submissions/5c955043-b94e-41c9-b4ed-1baa17cdae99

import Mathlib
import Definitions.hex_64.hex_14.Def_ModelRiskOT_Duality_extIntegral
import Definitions.hex_d2.hex_42.Def_ShortWDRODual_IP_Setting

open MeasureTheory ModelRiskOT.Duality ShortWDRODual.IP
open ShortWDRODual.Legendre (lamMul)
open scoped ENNReal

private lemma recover_from_gap {a b : EReal} (ha : a ≠ ⊤) (h : b ≤ a) :
    b = a - ((a - b).toENNReal : EReal) := by
  by_cases hb : a = ⊥
  · rw [hb, EReal.bot_sub]
    exact le_bot_iff.mp (h.trans hb.le)
  rw [EReal.coe_toENNReal ((EReal.sub_nonneg (.inl ha) (.inl hb)).mpr h)]
  lift a to ℝ using ⟨ha, hb⟩
  rw [sub_eq_add_neg _ b, EReal.sub_add_cancel_left, neg_neg]

theorem solution {X : Type*} [MeasurableSpace X] (φ : X × X → EReal)
    (hφtop : ∀ p, φ p ≠ ⊤) :
    DiagDomFun φ ↔
      ∃ (g : X → EReal) (lam : ℝ) (c : X → X → ℝ≥0∞),
        Measurable g ∧ (∀ x, g x ≠ ⊤) ∧ 0 ≤ lam ∧
          Measurable (fun p : X × X => c p.1 p.2) ∧ (∀ x, c x x = 0) ∧
            ∀ xh x, φ (xh, x) = g x - ShortWDRODual.Legendre.lamMul lam (c xh x) := by
  constructor
  · rintro ⟨hφ, hdom⟩
    let g : X → EReal := fun x => φ (x, x)
    have hg : Measurable g := hφ.comp (measurable_id.prodMk measurable_id)
    refine ⟨g, 1, fun xh x => (g x - φ (xh, x)).toENNReal,
      hg, fun x => hφtop (x, x), zero_le_one, ?_, ?_, ?_⟩
    · exact ((hg.comp measurable_snd).add hφ.neg).ereal_toENNReal
    · intro x
      exact EReal.toENNReal_of_nonpos EReal.sub_self_le_zero
    · intro xh x
      have hone (t : ℝ≥0∞) : lamMul 1 t = (t : EReal) := by
        by_cases ht : t = ⊤ <;> simp [lamMul, ht]
      rw [hone]
      exact recover_from_gap (hφtop (x, x)) (hdom xh x)
  · rintro ⟨g, lam, c, hg, _, hlam, hc, hdiag, hrep⟩
    constructor
    · have hm : Measurable (lamMul lam) := by
        unfold lamMul
        exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
          (measurable_const.mul measurable_coe_ennreal_ereal)
      have he : φ = fun p : X × X => g p.2 - lamMul lam (c p.1 p.2) :=
        funext fun p => hrep p.1 p.2
      rw [he]
      exact (hg.comp measurable_snd).add (hm.comp hc).neg
    · intro xh x
      rw [hrep xh x, hrep x x, hdiag x]
      apply EReal.sub_le_sub le_rfl
      have hzero : lamMul lam 0 = 0 := by simp [lamMul]
      rw [hzero]
      unfold lamMul
      split
      · exact le_top
      · exact EReal.mul_nonneg (EReal.coe_nonneg.mpr hlam) (EReal.coe_ennreal_nonneg _)
