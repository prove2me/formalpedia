-- Prove2me | Definitions.hex_d3.hex_77.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ArMixIff
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ArMixIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:52:33.562105+00:00
-- url     : https://prove2.me/theorems/d3775f81-ab4c-5bd5-9552-6dc242f736af
-- title:
--   Ar Mix Iff
-- statement:
--   Definitions and structural lemmas for Ar Mix Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/ArMixIff.lean

import Mathlib
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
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
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
namespace GlobalTheory.Published.Amb
def MixOn {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] (p : X ⟶ Sp k) (D : ℕ) (ι : Type) [Fintype ι]
    (M : HermLB p) (L : ι → HermLB p) : Prop :=
  ∀ (Φ : MvPolynomial (Option ι) ℝ →ₗ[ℝ] ℝ), IsArFun (fun o : Option ι => o.elim M L) D Φ →
    ∀ (n : ι → ℤ) (h : X → ℝ), (comb L n).IsArithHeight h →
    ∀ (r : M.B.ι → X.functionFieldˣ) (hr : IsRatSec M.B r), (comb L n).ArchIntegrable M D hr ∧
      Φ (MvPolynomial.X none * rename some (lin fun i => (n i : ℝ)) ^ D) =
        ∑ᶠ z, ((M.div hr).mult z : ℝ) * h z - (comb L n).archInt M D hr
def Heights : Prop := ∀ (k : Type) [CommRing k] (P : Scheme.{0}) [IsIntegral P] (q : P ⟶ Sp k) (N : ℕ),
  IsArithVar q N → GenSmooth q N → ∀ M : HermLB q, ∃ h, M.IsArithHeight h
def Form : Prop := ∀ (k : Type) [CommRing k] (P : Scheme.{0}) [IsIntegral P] (q : P ⟶ Sp k) (N : ℕ),
  IsArithVar q N → GenSmooth q N → ∀ (X : Scheme.{0}) [IsIntegral X] (i : X ⟶ P) [IsClosedImmersion i] (D : ℕ),
    IsArithVar (i ≫ q) D → ∀ (ι : Type) [Fintype ι] (M : ι → HermLB q), ∃ Φ, IsArFun (fun j => (M j).restr i) D Φ
def Mix : Prop := ∀ (k : Type) [CommRing k] (P : Scheme.{0}) [IsIntegral P] (q : P ⟶ Sp k) (N : ℕ),
  IsArithVar q N → GenSmooth q N → ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (i : X ⟶ P)
    [IsClosedImmersion i] (D : ℕ), IsArithVar (i ≫ q) D → ∀ (ι : Type) [Fintype ι] (M₀ : HermLB q) (M : ι → HermLB q),
      MixOn (i ≫ q) D ι (M₀.restr i) (fun j => (M j).restr i)
def Proj : Prop := ∀ (k : Type) [CommRing k] (P Q : Scheme.{0}) [IsIntegral P] [IsIntegral Q] (p : P ⟶ Sp k)
  (q : Q ⟶ Sp k) (N N' : ℕ), IsArithVar p N → GenSmooth p N → IsArithVar q N' → GenSmooth q N' →
    ∀ (F : Q ⟶ P) (hF : F ≫ p = q) (Y : Scheme.{0}) [IsIntegral Y] (j : Y ⟶ Q) [IsClosedImmersion j] (e : ℕ),
      IsArithVar (j ≫ q) e → topologicalKrullDim (closure ({F (j (genericPoint Y))} : Set P)) = (e + 1 : ℕ) →
      F.residueDegree (j (genericPoint Y)) ≠ 0 → ∀ (M : HermLB p) (h : P → ℝ) (h' : Q → ℝ), M.IsArithHeight h →
        (M.pull F hF).IsArithHeight h' →
          h' (j (genericPoint Y)) = (F.residueDegree (j (genericPoint Y)) : ℝ) * h (F (j (genericPoint Y)))
def Cycles : Prop := Heights ∧ Form ∧ Mix ∧ Proj
end GlobalTheory.Published.Amb


