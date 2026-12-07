-- Prove2me | solution 1 for GlobalTheory.BCT.StTw2Add.finite_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:17.950883+00:00
-- url     : https://prove2.me/submissions/c98c4eca-0f34-4848-be9c-2703050e3339

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Theorems.hex_36.hex_18.Thm_GlobalTheory_BCT_StTw2Add_twCl_eq_iff
import Theorems.hex_6d.hex_ed.Thm_GlobalTheory_BCT_StTw2Add_mk_rep
import Theorems.hex_93.hex_9f.Thm_GlobalTheory_BCT_StTw2Add_rep_mk_iff
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4d.hex_7a.Thm_Formalism_L2_DIV_mk_rep
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_85.hex_92.Thm_GlobalTheory_BCT_ClsFin_mk_rep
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
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StTw2Add
variable {G : Type} [Group G]
variable [TopologicalSpace G]
variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
namespace GlobalTheory.BCT.StTw2Add
theorem _root_.solution (θ₁ : G₁ →* G₁) (θ₂ : G₂ →* G₂) (P₁ : G₁ → Prop) (P₂ : G₂ → Prop)
    (h₁ : ∀ x g, P₁ (g⁻¹ * x * θ₁ g) ↔ P₁ x) (h₂ : ∀ x g, P₂ (g⁻¹ * x * θ₂ g) ↔ P₂ x)
    (f₁ : {c : TwCl θ₁ | P₁ c.rep}.Finite) (f₂ : {c : TwCl θ₂ | P₂ c.rep}.Finite) :
    {c : TwCl (θ₁.prodMap θ₂) | P₁ c.rep.1 ∧ P₂ c.rep.2}.Finite := by
  refine Set.Finite.of_finite_image (f := fun c : TwCl (θ₁.prodMap θ₂) =>
    ((Quot.mk _ c.rep.1 : TwCl θ₁), (Quot.mk _ c.rep.2 : TwCl θ₂))) ((f₁.prod f₂).subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨(rep_mk_iff θ₁ P₁ h₁ _).2 hc.1, (rep_mk_iff θ₂ P₂ h₂ _).2 hc.2⟩
  · intro c _ d _ hcd
    obtain ⟨g₁, hg₁⟩ := (twCl_eq_iff θ₁ _ _).1 (congrArg Prod.fst hcd)
    obtain ⟨g₂, hg₂⟩ := (twCl_eq_iff θ₂ _ _).1 (congrArg Prod.snd hcd)
    rw [← mk_rep _ c, ← mk_rep _ d]
    exact Quot.sound ⟨(g₁, g₂), Prod.ext hg₁ hg₂⟩
end GlobalTheory.BCT.StTw2Add
