-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeAct.finsum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:44.953645+00:00
-- url     : https://prove2.me/submissions/e1875941-e8b5-4649-8a7d-263f0c9a7594

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_7e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintEqOfLe
import Definitions.hex_8c.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompactStatement
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusHalfLeviAbsDet
import Definitions.hex_e4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexEqCard
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeAct
namespace GlobalTheory.CompanionTheory.HeckeAct
theorem _root_.solution {G : Type} [Group G] (K' : Subgroup G) (φ : G → ℂ) (hφ : ∀ g, ∀ k ∈ K', φ (g * k) = φ g) (x : G) :
    ∑ᶠ q : G ⧸ K', φ (x * q.out) = ∑ᶠ q : G ⧸ K', φ q.out := by
  refine Eq.trans ?_ (finsum_comp_equiv (MulAction.toPerm x : Equiv.Perm (G ⧸ K')))
  refine finsum_congr fun q => ?_
  have e : (MulAction.toPerm x : Equiv.Perm (G ⧸ K')) q = ((x * q.out : G) : G ⧸ K') := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [e]
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul K' (x * q.out)
  show φ (x * q.out) = φ ((x * q.out : G) : G ⧸ K').out
  rw [hs, hφ _ _ s.2]
end GlobalTheory.CompanionTheory.HeckeAct
