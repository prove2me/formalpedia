-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHecke.finsum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:03:17.450756+00:00
-- url     : https://prove2.me/submissions/7b215af3-c259-4ab4-9c0b-fd7a49b38651

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceIndicatorLevelLocalUnitary
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.TwTrLin PositivityTheory.Rg.BcB.F.Eig
open scoped Classical Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHecke
variable {G : Type} [Group G]
namespace GlobalTheory.CompanionTheory.LocHecke
theorem _root_.solution {M : Type} [AddCommMonoid M] (K' : Subgroup G) (F : G → M)
    (hr : ∀ k ∈ K', ∀ x, F (x * k) = F x) (g : G) :
    ∑ᶠ q : G ⧸ K', F (g * q.out) = ∑ᶠ q : G ⧸ K', F q.out := by
  have key : ∀ q : G ⧸ K', F (g * q.out) = F ((g • q : G ⧸ K').out) := by
    intro q
    have hq : (g • q : G ⧸ K') = ((g * q.out : G) : G ⧸ K') := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K' (g * q.out)
    rw [hq, hh, hr _ h.2]
  have e : ∑ᶠ q : G ⧸ K', F ((g • q : G ⧸ K').out) = ∑ᶠ q : G ⧸ K', F q.out :=
    finsum_comp_equiv (MulAction.toPerm g : Equiv.Perm (G ⧸ K')) (f := fun q => F q.out)
  rw [finsum_congr key, e]
end GlobalTheory.CompanionTheory.LocHecke
