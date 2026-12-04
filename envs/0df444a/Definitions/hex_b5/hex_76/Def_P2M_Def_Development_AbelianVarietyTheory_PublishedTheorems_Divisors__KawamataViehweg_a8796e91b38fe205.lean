-- Prove2me | Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T07:15:20.655483+00:00
-- url     : https://prove2.me/theorems/b5760c58-0921-5aeb-abea-fc252ab3ce85
-- title:
--   Kawamata Viehweg
-- statement:
--   Definitions and structural lemmas for Kawamata Viehweg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/KawamataViehweg.lean

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Theorems.hex_71.hex_f3.Thm_GlobalTheory_Adelic_smoothOfRelativeDimension_pspace
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic
namespace GlobalTheory.Published
def KawamataViehweg : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{0}) [Algebra k Γ(X, ⊤)]
    [IsIntegral X] (D : ℕ) [SmoothOfRelativeDimension D (strHom k X)],
    IsProjOver (strHom k X) →
    ∀ (K : CanonLB (strHom k X) D) (N : LB X), IsNef k N → IsBig k N →
      ∀ q : ℕ, 0 < q → Subsingleton (coh (LB.toMod (tens K.bundle N)) q)
open GlobalTheory.ProjSpace in

example (D : ℕ) : IsIntegral (PSpace ℂ D) ∧ IsProjOver (strHom ℂ (PSpace ℂ D)) ∧
    IsNef ℂ (O1 ℂ D) ∧ IsBig ℂ (O1 ℂ D) ∧
    ∃ _ : SmoothOfRelativeDimension D (strHom ℂ (PSpace ℂ D)),
      Nonempty (CanonLB (strHom ℂ (PSpace ℂ D)) D) := by
  rw [strHom_eq (algebraMap_top_eq ℂ D)]
  have hs := Adelic.smoothOfRelativeDimension_pspace ℂ D
  exact ⟨inferInstance, isProjOver_str ℂ D, isNef_twistingSheaf ℂ D, isBig_twistingSheaf ℂ D,
    hs, CanonLB.nonempty⟩
end GlobalTheory.Published


