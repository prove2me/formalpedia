-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.pickAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:13:44.760836+00:00
-- url     : https://prove2.me/submissions/a4021f48-7055-45d6-941d-58f5e64ad817

import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
import Definitions.hex_b4.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Imports
import Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_VBBMonomialOne
import Definitions.hex_79.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SizeStep
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_2e.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_GramExponentArithmetic
import Theorems.hex_3b.hex_24.Thm_Formalism_MainNotions_Proposition5Numerics_jpok_upd
import Theorems.hex_21.hex_2a.Thm_Formalism_MainNotions_Proposition5Numerics_exists_unit_coeff
import Theorems.hex_e4.hex_73.Thm_Formalism_InvariantFactorPaths_PW_LatticeBasis_exists_unit_coeff
import Theorems.hex_e6.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_zero_alt
import Theorems.hex_a4.hex_48.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_alg
import Theorems.hex_9d.hex_35.Thm_Formalism_MainNotions_Proposition5Numerics_pick_core
import Theorems.hex_9e.hex_f9.Thm_Formalism_MainNotions_Proposition5Numerics_thL_arith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (p : ℕ) [hpF : Fact p.Prime] {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (w : O) (hw2 : w ^ 2 = (p : O)) (hwi : Irreducible w)
    (hk : m + 1 = r + K) (Fr : Frames n' r) [NeZero Fr.J] (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ) (hcP : 1 ≤ cP)
    (d : Fin n' → ℕ) (Dn : ℝ)
    (hB : ∀ (j : ZMod Fr.J) (u : ℕ), u < segmentLetterCount Fr j + r →
      3 / 8 * slU Fr p deg Y (r + K) (segmentLetterCount Fr) j u < Bo p Fr deg (segZ j) (posU Fr (segmentLetterCount Fr j) (segZ j) u) / 2)
    (hDig : DigFacts Fr p O hk (segmentLetterCount Fr) d)
    (hJP : ∀ Dt : SignedChainData p O r Fr.J, JPAt (K := K) p O Dt)
    (hNo : ∀ Dt : SignedChainData p O r Fr.J, NoAt (K := K) p O Fr cP Dt)
    (hGa : GaAt (K := K) p O Fr (segmentLetterCount Fr))
    (hSz : SizeAt (K := K) p Fr (segmentLetterCount Fr) d Dn)
    (G : MvPolynomial (TV n' (m + 1)) (KK O)) (hdeg : HasMultideg G d) (h0 : InWj w G 0) (h1 : ¬ InWj w G 1)
    (hMem : MemAt p O hk Fr deg Y N₁ G' cP G) :
    PickAt p O hk Fr deg Y N₁ G' cP d (kapFl p (m + 1) d) Dn G := by
  have hGint : CoefGe p G 0 := by
    intro mo
    obtain ⟨c, hc⟩ := h0 mo
    rw [hc]
    exact geQ_alg S _

  obtain ⟨mo0, hmo0⟩ := exists_unit_coeff (p := p) w hwi G h0 h1
  have hmo0s : mo0 ∈ G.support := by
    rw [mem_support_iff]
    intro h
    rw [h, valuation_zero_alt] at hmo0
    exact WithTop.top_ne_zero hmo0
  have hmo0d : ∀ s, multideg mo0 s = d s := ((mem_restrictSupport_iff (KK O)).1 hdeg) hmo0s
  obtain ⟨hBlk, hcoef, hdp, hdn, hfact⟩ := (hDig G hdeg).2.2 mo0 hmo0s
  generalize classOf Fr p hk (segmentLetterCount Fr) mo0 = rho at hBlk hcoef hfact
  generalize blkPl Fr p hk (segmentLetterCount Fr) mo0 = dPl at hBlk hcoef hfact hdp
  generalize blkNo Fr p hk (segmentLetterCount Fr) mo0 = dNo at hBlk hcoef hfact hdn
  generalize plMon Fr p hk (segmentLetterCount Fr) mo0 = bp0 at hcoef hfact hdp
  generalize noMon Fr p hk (segmentLetterCount Fr) mo0 = bn0 at hcoef hfact hdn
  obtain ⟨hgnU, hgpU, ga, hgau, hgaeq, hgadig⟩ := hGa rho hBlk.1

  obtain ⟨thF, hthF⟩ : ∃ thF : (ZMod Fr.J → ℕ → Fin K → ℤ) → ∀ j : ZMod Fr.J, Fin (segmentLetterCount Fr j + 1) → ℝ,
      ∀ ka j i, thF ka j i = thStar Fr p deg Y (r + K) (mStar p Fr (r + K) N₁ (p ^ G') cP) (segmentLetterCount Fr) K ka j i.val -
        slU Fr p deg Y (r + K) (segmentLetterCount Fr) j i.val / 8 := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨thLF, hthLF0⟩ : ∃ thLF : (ZMod Fr.J → ℕ → Fin K → ℤ) → ZMod Fr.J → Fin r → ℝ,
      ∀ ka j mm, thLF ka j mm = thStar Fr p deg Y (r + K) (mStar p Fr (r + K) N₁ (p ^ G') cP) (segmentLetterCount Fr) K ka j
          (segmentLetterCount Fr j + (r - 1 - mm.val)) - 3 / 8 * slU Fr p deg Y (r + K) (segmentLetterCount Fr) j (segmentLetterCount Fr j + (r - 1 - mm.val)) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hthLF : ∀ ka j (mm : Fin r), mm.val + 2 ≤ r → 0 < thLF ka j mm := by
    intro ka j mm hm
    rw [hthLF0]
    exact thL_arith _ _ _ (hB j (segmentLetterCount Fr j + (r - 1 - mm.val)) (by omega)) (le_max_left _ _)

  obtain ⟨ka, e, hJPOK, hvle⟩ := hJP (mkDt Fr p deg Y (r + K) O dPl (thF fun _ _ _ => 0) (thLF fun _ _ _ => 0)
    (hthLF fun _ _ _ => 0) cP hcP ga hgau hgadig) dNo _ ((hDig G hdeg).2.1 rho dPl dNo bp0)
  have hJPOK2 := jpok_upd p O (mkDt Fr p deg Y (r + K) O dPl (thF fun _ _ _ => 0) (thLF fun _ _ _ => 0)
    (hthLF fun _ _ _ => 0) cP hcP ga hgau hgadig) (thF ka) (thLF ka) (hthLF ka) dNo ka e hJPOK
  have hTP : SignedChainDegreeCondition p O Fr deg Y N₁ G' cP
      (updTh p O (mkDt Fr p deg Y (r + K) O dPl (thF fun _ _ _ => 0) (thLF fun _ _ _ => 0)
      (hthLF fun _ _ _ => 0) cP hcP ga hgau hgadig) (thF ka) (thLF ka) (hthLF ka)) dPl ka :=
    ⟨⟨rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun j i => hthF ka j i,
      fun j mm _ => hthLF0 ka j mm⟩, rfl, fun _ _ => rfl⟩
  exact pick_core p O S w hw2 hk Fr deg Y N₁ G' cP d Dn
    (updTh p O (mkDt Fr p deg Y (r + K) O dPl (thF fun _ _ _ => 0) (thLF fun _ _ _ => 0)
      (hthLF fun _ _ _ => 0) cP hcP ga hgau hgadig) (thF ka) (thLF ka) (hthLF ka)) dPl dNo ka rho hTP hBlk hDig
    hgnU hgpU hgaeq e hJPOK2 (hNo _) hSz G hdeg
    hGint hMem mo0 hmo0 hmo0d bp0 bn0 hcoef hdp hdn hfact hvle
end Formalism.MainNotions.Proposition5Numerics
