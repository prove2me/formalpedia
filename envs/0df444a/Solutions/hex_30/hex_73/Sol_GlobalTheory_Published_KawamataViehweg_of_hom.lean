-- Prove2me | solution 1 for GlobalTheory.Published.KawamataViehweg.of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:55:10.082512+00:00
-- url     : https://prove2.me/submissions/7248ee85-dc5c-48b0-b5cc-0ed1abc3cfe7

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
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
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
namespace KawamataViehweg
theorem _root_.solution (h : KawamataViehweg) {k : Type} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] [IsIntegral X] {p : X ⟶ Sp k}
    (hp : ∀ r, algebraMap k Γ(X, ⊤) r = p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))
    {D : ℕ} [SmoothOfRelativeDimension D p] (hX : IsProjOver p) (K : CanonLB p D) {N : LB X}
    (h₁ : IsNef k N) (h₂ : IsBig k N) {q : ℕ} (hq : 0 < q) :
    Subsingleton (coh (LB.toMod (tens K.bundle N)) q) := by
  obtain rfl := strHom_eq hp
  exact h k X D hX K N h₁ h₂ q hq
end KawamataViehweg
end GlobalTheory.Published
