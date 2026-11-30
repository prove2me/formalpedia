-- Prove2me | Definitions.hex_84.hex_5c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PerFrLact
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_PerFrLact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:41:24.037131+00:00
-- url     : https://prove2.me/theorems/845c45a8-390d-5c4b-b469-4f097e35d6e2
-- title:
--   Per Fr Lact
-- statement:
--   Definitions and structural lemmas for Per Fr Lact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PerFrLact.lean

import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Equiv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end Equiv
section Fam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
def GamExt {g : ℕ} {ty : Fin g → (E →+* ℂ)} {σ' : KA l →+* ℂ} (F : FamilyUnif Xo σ' ty) (M : ModelsOf F r) : Prop :=
  ModelBase M → ∀ k (gam : (F.Di k).La ≃ₗ[𝓞 E] (F.Di k).La),
    (∀ a b, (F.Di k).EF (gam a) (gam b) = (F.Di k).EF a b) →
    (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) (F.Di k).La), ∃ b, gam a = a + l.M • b) →
    (∀ a, ∃ b, gam a = a + l.A • b) →
    ∃ g0 ∈ (M.X k).Γ, ∀ a, (g0 : Matrix (Fin r) (Fin r) E) *ᵥ (M.φ k a : Fin r → E) = (M.φ k (gam a) : Fin r → E)
def FrDet {g : ℕ} (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ))
    (F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1))
    (M : ModelsOf F r) : Prop :=
  ModelBase M → IsTypeFn H Dw.p Dw.q (fun j => relab c σ (e j).1) →
    ∀ k (x' x'' : Frame (M.X k).Ψ r), (∀ τ, (mat x' τ).det ≠ 0) → (∀ τ, (mat x'' τ).det ≠ 0) →
      ∀ C : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ,
        (∀ τ (i j : Fin (Dw.mult τ)), j < i → C τ i j = 0) → (∀ τ i, C τ i i ≠ 0) →
        (∀ a, pmOf e M k x'' a = blkL e C (pmOf e M k x' a)) → ∃ b ∈ Bor (M.X k).Ψ r, x' = rmul x'' b
end Fam
end Formalism.L2.Pj


