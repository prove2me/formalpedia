-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.theorem_five_split_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:28:16.780197+00:00
-- url     : https://prove2.me/submissions/462b7a9c-f314-497c-8526-8ad3ca6e214c

import Definitions.hex_4a.hex_bd.Def_Formalism_WachLatticeTwists_StatementSplit
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_04.hex_1a.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_TheoremFiveSplitOfBounds
import Theorems.hex_31.hex_db.Thm_Formalism_RepresentationBoundsCohomology_split_sum_rows_columns_le
import Theorems.hex_61.hex_47.Thm_Formalism_RepresentationBoundsCohomology_split_summand_le
import Theorems.hex_6b.hex_63.Thm_Formalism_NG_n5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology
namespace Formalism.RepresentationBoundsCohomology
theorem _root_.solution (hR : Formalism.RepresentationBoundsCohomology.StatRowColength.{0, 0}) (hH : Formalism.RepresentationBoundsCohomology.SubmoduleLengthBound.{0, 0})
    (hJC : Formalism.RepresentationBoundsCohomology.StatJumpsColumn.{0}) (hJR : Formalism.RepresentationBoundsCohomology.StatJumpsRow.{0}) : Formalism.RepresentationBoundsCohomology.LengthBoundViaSplitting := by
  intro O _ _ _ X X' T T' Z p q b hT hZ d _ _ R' _ hdet Tc _ _ _ _ G _ r χ E e₁ δ ι _ _ colIdx hinj
    D j e' Kc k0 hE he₁ hloc g₀ n hspan π' ρπ hρπ t ht bl hbl ρk hsurj hblk _ _ _ hcard hsize
    sE tE δO ℓ cB what₂ qs lenRow deg vζ s vhE H0 Sha hEsum hk0 NNc cols eO vδ N h0
    hb0E hb0δ hb0τ hb0iso hb0lift hb0loc hc2 hc1 conj nlam m c0 Mrow _ _ _ Irow
    cloudC lowsC cloudR lowsR h0C h0R hrows hlen hlift hH0 hJC' hJR'
  have key := Formalism.NG.n5 O X X' T T' Z p q b hT hZ d R' hdet Tc G r χ E e₁ δ ι colIdx hinj
    D j e' Kc k0 hE he₁ hloc g₀ n hspan π' ρπ hρπ t ht bl hbl ρk hsurj hblk hcard hsize
    sE tE δO ℓ cB what₂ qs lenRow deg vζ s vhE H0 Sha hEsum hk0
    hb0E hb0δ hb0τ hb0iso hb0lift hb0loc hc2 hc1
  have hper : ∀ w ∈ cols, j w ≤ nlam w * m ∧ lenRow (conj w) ≤
      ((nlam w * m : ℕ) : ℕ∞) * ((e' w : ℕ∞) * eO) + N * ((c0 w : ℕ∞) * eO) := by
    intro w hw

    have hj : j w ≤ nlam w * m := by
      obtain ⟨h1, h2, h3, h4⟩ := hJC' w hw
      have := hJC (Fin (nlam w)) (cloudC w) (lowsC w) m (j w) (h0C w) h1 h2 h3 h4
      simpa [Fintype.card_fin] using this

    have hrk : Module.finrank O (Mrow (conj w)) ≤ nlam w * m := by
      obtain ⟨h1, h2, h3, h4⟩ := hJR' w hw
      have := hJR (Fin (nlam w)) (cloudR w) (lowsR w) m (Module.finrank O (Mrow (conj w))) (h0R w)
        h1 h2 h3 h4
      simpa [Fintype.card_fin] using this
    have hcol := hR O (Mrow (conj w)) (Irow (conj w)) ℓ (e' w) (hlift w hw)
    obtain ⟨H, hHk, hHt⟩ := hH0 w hw
    have htor := hH O {a // bl a = 0} H ℓ (c0 w) hHk
    have hL : lenRow (conj w) ≤
        ((nlam w * m : ℕ) : ℕ∞) * ((e' w : ℕ∞) * eO) + N * ((c0 w : ℕ∞) * eO) := by
      rw [hlen w hw]
      refine hcol.trans ?_
      have hrk' : (Module.finrank O (Mrow (conj w)) : ℕ∞) ≤ ((nlam w * m : ℕ) : ℕ∞) := by
        exact_mod_cast hrk
      gcongr
      exact hHt.trans htor
    exact ⟨hj, hL⟩
  refine ⟨fun w hw => (hper w hw).1, fun w hw => (hper w hw).2, ?_⟩
  refine split_sum_rows_columns_le _ what₂ cols conj lenRow
    (fun w => eO * (e' w : ℕ∞) + (j w : ℕ∞) * (eO * (e' w : ℕ∞) + vδ) + 2 * vδ + h0 w)
    (fun w => eO * (e' w : ℕ∞) + ((nlam w * m : ℕ) : ℕ∞) * (eO * (e' w : ℕ∞) + vδ) + 2 * vδ +
          h0 w + ((nlam w * m : ℕ) : ℕ∞) * ((e' w : ℕ∞) * eO) + N * ((c0 w : ℕ∞) * eO))
    _ _ _ _ _ _ _ key hrows ?_
  intro w hw
  exact split_summand_le _ _ _ _ _ _ _ (j w) (nlam w * m) (hper w hw).1 (hper w hw).2
end Formalism.RepresentationBoundsCohomology
