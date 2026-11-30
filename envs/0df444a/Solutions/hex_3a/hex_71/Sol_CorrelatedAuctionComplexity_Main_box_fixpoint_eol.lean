-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.box_fixpoint_eol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:17:06.805173+00:00
-- url     : https://prove2.me/submissions/a17abf95-e9d2-4cb0-a246-1e66d7bb3fba

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Theorems.hex_28.hex_98.Thm_CorrelatedAuctionComplexity_Main_grid_fixpoint_eol
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

set_option autoImplicit false

open Turing.MultiTapeTM in
theorem solution (P : TetrisHard.Rows.SearchProblem)
    (dF MF : List Bool → ℕ) (Lf : List Bool → ℚ)
    (Tm : List Bool → List ℚ → List ℚ) (ans : List Bool → List ℚ → List Bool)
    (hd : ComputableInPolyTime dF encBits encUnary)
    (hM : ComputableInPolyTime MF encBits encNat)
    (hT : ComputableInPolyTime (fun p : List Bool × List ℚ => Tm p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) (encList Encoding.encRat))
    (hA : ComputableInPolyTime (fun p : List Bool × List ℚ => ans p.1 p.2)
      (encPair encBits (encList Encoding.encRat)) encBits)
    (hspec : ∀ s, P.valid s →
      1 ≤ MF s ∧ 0 ≤ Lf s ∧
      (∀ z : List ℚ, z.length = dF s → (∀ i < dF s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        ∀ i < dF s, 0 ≤ (Tm s z).getD i 0 ∧ (Tm s z).getD i 0 ≤ 1) ∧
      (∀ z z' : List ℚ, z.length = dF s → z'.length = dF s →
        (∀ i < dF s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        (∀ i < dF s, 0 ≤ z'.getD i 0 ∧ z'.getD i 0 ≤ 1) →
        ∀ δ : ℚ, 0 ≤ δ → (∀ i < dF s, |z.getD i 0 - z'.getD i 0| ≤ δ) →
          ∀ i < dF s, |(Tm s z).getD i 0 - (Tm s z').getD i 0| ≤ Lf s * δ) ∧
      (∀ z : List ℚ, z.length = dF s → (∀ i < dF s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
        (∀ i < dF s, |(Tm s z).getD i 0 - z.getD i 0| ≤
          ((dF s : ℚ) + 1) * ((dF s : ℚ) * (2 * ((dF s : ℚ) + 1) * (1 + Lf s) + 2)) / (MF s : ℚ)) →
        P.answer s (ans s z))) :
    CardinalMatching.SearchReduces P QuasiStrictNE.EndOfLine := by
  refine CorrelatedAuctionComplexity.Main.grid_fixpoint_eol P dF MF Lf Tm ans hd hM hT hA (fun s hs => ?_)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hspec s hs
  refine ⟨h1, h2, h3, h4, fun z hz hg hc => h5 z hz (fun i hi => ?_) hc⟩
  obtain ⟨l, -, hl⟩ := hg i hi
  rw [hl]
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
