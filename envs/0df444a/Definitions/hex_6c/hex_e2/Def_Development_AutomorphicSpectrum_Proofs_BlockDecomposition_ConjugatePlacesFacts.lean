-- Prove2me | Definitions.hex_6c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugatePlacesFacts
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugatePlacesFacts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:19:44.106411+00:00
-- url     : https://prove2.me/theorems/6ce26127-34fa-515b-9df2-4522d466d676
-- title:
--   Conjugate Places Facts
-- statement:
--   Definitions and structural lemmas for Conjugate Places Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjugatePlacesFacts.lean

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
namespace GlobalTheory.CompanionTheory.ConjAtPlaces
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
abbrev cc : E ≃+* E := (IsCMField.complexConj E).toRingEquiv
def conjPerm : Equiv.Perm (HeightOneSpectrum (𝓞 E)) where
  toFun := conjSrc (cc E)
  invFun := conjSrc (cc E)
  left_inv := GlobalTheory.ThetaPull.conjSrc_conjSrc
  right_inv := GlobalTheory.ThetaPull.conjSrc_conjSrc
variable {E}
def conjCompl (w : HeightOneSpectrum (𝓞 E)) : (conjPerm E w).adicCompletion E ≃+* w.adicCompletion E :=
  RingEquiv.ofBijective (conjLoc (cc E) w)
    ⟨(conjLoc (cc E) w).injective, GlobalTheory.CuspRep.ParLaws.conjLoc_surjective (cc E) w⟩
end GlobalTheory.CompanionTheory.ConjAtPlaces
end


