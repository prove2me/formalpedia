-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SliceFubini.prod_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:04:23.669338+00:00
-- url     : https://prove2.me/submissions/037a5eb0-93cf-447c-beea-37a655a94e7c

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Definitions.hex_d7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuotNormaliserIndicator
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SliceFubini
variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
  [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
  [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
namespace GlobalTheory.CompanionTheory.SliceFubini
theorem _root_.solution {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {D₁ : Set G₁} {D₂ : Set G₂}
    (h₁ : ∀ g : G₁, ∃! h : H₁, (h : G₁) * g ∈ D₁) (h₂ : ∀ g : G₂, ∃! h : H₂, (h : G₂) * g ∈ D₂)
    (g : G₁ × G₂) : ∃! h : H₁.prod H₂, (h : G₁ × G₂) * g ∈ D₁ ×ˢ D₂ := by
  obtain ⟨a, ha, ua⟩ := h₁ g.1
  obtain ⟨b, hb, ub⟩ := h₂ g.2
  refine ⟨⟨((a : G₁), (b : G₂)), ⟨a.2, b.2⟩⟩, ⟨ha, hb⟩, ?_⟩
  rintro ⟨⟨x, y⟩, hx, hy⟩ ⟨m₁, m₂⟩
  have e₁ := ua ⟨x, hx⟩ m₁
  have e₂ := ub ⟨y, hy⟩ m₂
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg Subtype.val e₁
  · exact congrArg Subtype.val e₂
end GlobalTheory.CompanionTheory.SliceFubini
