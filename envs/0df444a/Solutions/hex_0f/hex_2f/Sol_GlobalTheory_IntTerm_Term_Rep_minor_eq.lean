-- Prove2me | solution 1 for GlobalTheory.IntTerm.Term.Rep.minor_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:31:41.705582+00:00
-- url     : https://prove2.me/submissions/8cd37b60-cefb-4b87-af92-e8d6d94239ec

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_21.hex_20.Thm_GlobalTheory_IntTerm_Transp_lead_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E] {σ : E →+* E} {n r g : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {T T' : E} {P A B : Matrix (Fin n) (Fin (r + 1)) E} {Λ : Submodule (𝓞 E) (Fin n → E)}
open GlobalTheory.IntTerm.Term
variable (t : Term σ J T' g P)
variable {t}
theorem solution (h : t.Rep Λ A) (l : ℕ) (hl : l ≤ r + 1) :
    t.minor l hl = SgAlg.lead (pairM σ J A P) l hl := by
  exact (Transp.lead_eq h l hl).symm
