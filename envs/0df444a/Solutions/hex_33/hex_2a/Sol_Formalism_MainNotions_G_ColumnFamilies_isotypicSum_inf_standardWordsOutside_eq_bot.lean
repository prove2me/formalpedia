-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.isotypicSum_inf_standardWordsOutside_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:10:16.949837+00:00
-- url     : https://prove2.me/submissions/cea3a5f1-acca-4095-af9f-020a86c56616

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
import Theorems.hex_e2.hex_87.Thm_Formalism_MainNotions_G_ColumnFamilies_eq_zero_of_multidegreeProj_eq_zero
import Theorems.hex_d3.hex_a4.Thm_Formalism_MainNotions_G_ColumnFamilies_isotypicSumInitialLetters_multidegreeProj
import Theorems.hex_bb.hex_e1.Thm_Formalism_MainNotions_G_ColumnFamilies_standardWordsWeightOutside_multidegreeProj
import Theorems.hex_4a.hex_de.Thm_Formalism_MainNotions_G_ColumnFamilies_span_standardWords_eq_span_image
import Theorems.hex_ef.hex_9c.Thm_Formalism_MainNotions_G_ColumnFamilies_lower_set_types_span
import Theorems.hex_76.hex_c7.Thm_Formalism_MainNotions_G_ColumnFamilies_standardPath_basis_any_ring
import Theorems.hex_f1.hex_db.Thm_Formalism_MainNotions_G_Joints_polProj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable (D : Formalism.BasicNotions.D7) (F : Type) [Field F] [CharZero F] {N m : ℕ} (LL : Letters (Fin N)) (i : Fin (N + 1))
  (pi : Set (Fin m → ℤ))
include D
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hpi : DomLowerSet pi) (x : MvPolynomial (Fin N × Fin m) F) (hU : x ∈ standardWordsWeightOutside F LL i pi)
    (hT : x ∈ isotypicSumInitialLetters F LL i pi) : x = 0 := by
  apply eq_zero_of_multidegreeProj_eq_zero
  intro b
  have h1 := standardWordsWeightOutside_multidegreeProj F LL i pi b x hU
  have h2 : polProj F b x ∈ Pol F m b ⊓ (⨆ a ∈ pi, isoSub (glOps F m LL {l | l.val < i.val}) a) :=
    ⟨polProj_mem b x, isotypicSumInitialLetters_multidegreeProj F LL i pi b x hT⟩
  rw [lower_set_types_span D F N m LL b i pi hpi, span_standardWords_eq_span_image F LL b (fun P => P.mu i ∈ pi)] at h2
  rw [span_standardWords_eq_span_image F LL b (fun P => P.mu i ∉ pi)] at h1
  have hd := (standardPath_basis_any_ring F N m LL b).1.disjoint_span_image
    (s := {x : WI m N LL b | x.1.1.mu i ∉ pi}) (t := {x : WI m N LL b | x.1.1.mu i ∈ pi})
    (Set.disjoint_left.2 fun x h1 h2 => h1 h2)
  exact (Submodule.disjoint_def.1 hd) _ h1 h2
end Formalism.MainNotions.G.ColumnFamilies
