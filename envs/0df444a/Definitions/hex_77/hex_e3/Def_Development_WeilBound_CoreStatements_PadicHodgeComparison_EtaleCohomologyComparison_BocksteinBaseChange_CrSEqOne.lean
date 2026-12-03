-- Prove2me | Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T06:52:06.148199+00:00
-- url     : https://prove2.me/theorems/77e3734f-bf3e-546b-a020-c0f5d5bbd0d1
-- title:
--   Cr SEq One
-- statement:
--   Definitions and structural lemmas for Cr SEq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/CrSEqOne.lean

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison
universe u v w
section
variable {O : Type} [CommRing O] {F : B.Fn O} {b : Base} {ht : b.t = 1} {κ : O →+* b.R ⧸ b.I}
theorem cr_s_eq_one (T : Thick (F.cr b ht κ)) : T.s = 1 := by
  have h := (Finset.prod_of_isEmpty (ι := Empty) _).symm.trans T.hs
  rw [ht, map_one, mul_one] at h
  exact Units.ext h.symm
def crHom {T T' : Thick (F.cr b ht κ)} (φ : T.B →+* T'.B) (comm : ∀ r, φ (T.i r) = T'.i r) (dp : IsDPMorphism T.δ T'.δ φ)
    (pt : ∀ h, F.Pt.map (CommRingCat.ofHom (Ideal.quotientMap T'.J φ h)) T.y.1.2 = T'.y.1.2) : T ⟶ T' where
  φ := φ
  u j := j.elim
  comm := comm
  dp := dp
  hle := Ideal.map_le_iff_le_comap.1 dp.1
  pt := Subtype.ext (Prod.ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun r => by
    have h1 : T.y.1.1 (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk T.J (T.i r) := T.w r
    have h2 : T'.y.1.1 (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk T'.J (T'.i r) := T'.w r
    change Ideal.quotientMap T'.J φ (Ideal.map_le_iff_le_comap.1 dp.1) (T.y.1.1 (Ideal.Quotient.mk _ r)) = T'.y.1.1 (Ideal.Quotient.mk _ r)
    rw [h1, h2, Ideal.quotientMap_mk, comm])) (pt _))
  hx j := j.elim
  hs := by
    rw [cr_s_eq_one T, cr_s_eq_one T']
    exact ((congrArg₂ (· * ·) (Finset.prod_of_isEmpty (ι := Empty) _) (map_one _)).trans (mul_one 1)).symm
  hv j := j.elim
end
end CrystallineSemistableComparison


