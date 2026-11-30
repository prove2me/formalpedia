-- Prove2me | solution 1 for GlobalTheory.Published.LanglandsSumMultiplicityOne.isSubquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:40:27.226157+00:00
-- url     : https://prove2.me/submissions/7a8375cd-4c0a-458b-969e-a19976c62b52

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Published
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
  {𝔪 𝔫 : Multiset (Segment k)} {r t : ℕ} {π₁ : IrrRep (GL (Fin r) k)} {π₂ : IrrRep (GL (Fin t) k)}
namespace GlobalTheory.Published
namespace LanglandsSumMultiplicityOne
theorem _root_.solution (H : LanglandsSumMultiplicityOne) (h₁ : IsL 𝔪 π₁.ρ) (h₂ : IsL 𝔫 π₂.ρ)
    {π : IrrRep (GL (Fin (r + t)) k)} (h : IsL (𝔪 + 𝔫) π.ρ) : IsSubquotient π.ρ (prod₂ π₁.ρ π₂.ρ) :=
  JHMult.jhMult_ne_zero_iff.1 (by rw [(H k 𝔪 𝔫 r t π₁ π₂ h₁ h₂).2 π h]; exact one_ne_zero)
end LanglandsSumMultiplicityOne
end GlobalTheory.Published
