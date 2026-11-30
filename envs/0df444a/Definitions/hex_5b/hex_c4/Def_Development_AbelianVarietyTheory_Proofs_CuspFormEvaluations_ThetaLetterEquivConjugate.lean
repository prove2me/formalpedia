-- Prove2me | Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:39:46.541708+00:00
-- url     : https://prove2.me/theorems/5bc4f87e-2ff7-428b-8fd5-e71ddaec10a7
-- title:
--   Theta Letter Equiv Conjugate
-- statement:
--   Definitions and structural lemmas for Theta Letter Equiv Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaLetterEquivConjugate.lean

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
namespace GlobalTheory.Harm
section Abstract
variable {ι : Type} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
  (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) (n : ℕ)
noncomputable def typeLetterEquiv : Formalism.L2.Pj.Letter ι dim n ≃ Var {τ // Ψ τ} p q (Fin n) :=
  ((⟨fun x => (⟨x.1, x.2.1⟩, x.2.2), fun y => ⟨y.1.1, y.1.2, y.2⟩, fun _ => rfl, fun _ => rfl⟩ :
    Formalism.L2.Pj.Letter ι dim n ≃ (Σ τ : ι, Fin (dim τ)) × Fin n).trans
    ((halfRowEquiv hσ hΨ hp hq).prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
variable {n}
variable {K : Type} [Field K]
end Abstract
section Datum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H)
  {l : Level H} (c : Coeff l) (n : ℕ)
noncomputable def thetaLetterEquiv : LtN Dw n ≃ Var {τ : E →+* ℂ // InPsi H τ} Dw.p Dw.q (Fin n) :=
  typeLetterEquiv (Ψ := InPsi H) (ComplexEmbedding.involutive_conjugate E) (not_mem_hostType_iff H)
    (fun _ => mult_of_mem Dw) (fun _ => mult_conjEmb_of_mem Dw) n
variable {n}
end Datum
end GlobalTheory.Harm


