-- Prove2me | solution 1 for GlobalTheory.T.normalizing_element_fundamental_domain_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:37:44.555902+00:00
-- url     : https://prove2.me/submissions/8b438dbe-abf5-4513-a081-fbe176d856f8

import Mathlib
import Definitions.hex_ca.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizingElementFundamentalDomainScaling
import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizingElementFundamentalDomainScalingStatement
import Theorems.hex_09.hex_c2.Thm_GlobalTheory_SupMeas_isFundamentalDomain_conj_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory.SupMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G) (m : G), IsClosed (N : Set G) → (∀ n ∈ N, m * n * m⁻¹ ∈ N ∧ m⁻¹ * n * m ∈ N) → ∀ (νN : Measure N) (E : Set N), IsFundamentalDomain (Q.subgroupOf N) E νN → ∀ c : ENNReal, c ≠ 0 → (∀ S : Set N, c * νN (Subtype.val ⁻¹' ((fun g => m⁻¹ * g * m) '' (Subtype.val '' S))) = νN S) → IsFundamentalDomain ((Q.map (MulAut.conj m⁻¹).toMonoidHom).subgroupOf N) (Subtype.val ⁻¹' ((fun g => m⁻¹ * g * m) '' (Subtype.val '' E))) νN := by
  first | exact @GlobalTheory.SupMeas.isFundamentalDomain_conj_inv | exact GlobalTheory.SupMeas.isFundamentalDomain_conj_inv | (intros; apply GlobalTheory.SupMeas.isFundamentalDomain_conj_inv <;> assumption)
end _root_.GlobalTheory.T
