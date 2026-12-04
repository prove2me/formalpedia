-- Prove2me | Definitions.hex_7c.hex_21.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Divisibility__PairingExists_c8dcba93bf06cf78
-- name    : P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Divisibility__PairingExists_c8dcba93bf06cf78
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:03:26.997303+00:00
-- url     : https://prove2.me/theorems/7c21d0ce-87c2-53cb-8034-1640cab7f0b3
-- title:
--   Pairing Exists
-- statement:
--   Definitions and structural lemmas for Pairing Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Divisibility₂/PairingExists.lean

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_ee.hex_7f.Thm_GlobalTheory_Published_ArMix_vertical
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts
namespace GlobalTheory.CompanionTheory.Ar.BGS
variable {k : Type} [CommRing k] {X : Scheme.{0}}
structure IsPairing (p : X ⟶ Sp k) (T : ∀ d : ℕ, (Fin d → HermLB p) → X → ℝ) : Prop where

  iso : ∀ (d : ℕ) (L M : Fin d → HermLB p) (x : X), (∀ i, (L i).Isometric (M i)) → T d L x = T d M x

  symm : ∀ (d : ℕ) (L : Fin d → HermLB p) (e : Equiv.Perm (Fin d)) (x : X), T d (fun i => L (e i)) x = T d L x

  add : ∀ (d : ℕ) (A B : HermLB p) (L : Fin d → HermLB p) (x : X),
    T (d + 1) (Fin.cons (A.tens B) L) x = T (d + 1) (Fin.cons A L) x + T (d + 1) (Fin.cons B L) x

  vertical : ∀ (N : HermLB p) (Z : Scheme.{0}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z] (κ : Type)
    [Field κ] [Finite κ] [Algebra κ Γ(Z, ⊤)] (d : ℕ), topologicalKrullDim Z = d →
    T d (fun _ => N) (i (genericPoint Z)) = topSelfIntersection κ (N.B.pull i) d * Real.log (Nat.card κ)

  point : ∀ (N : HermLB p) (Z : Scheme.{0}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    [IsLocallyNoetherian Z], CharZero Γ(Z, ⊤) → topologicalKrullDim Z = 1 →
    ∀ (r : (N.restr i).B.ι → Z.functionFieldˣ) (hr : IsRatSec (N.restr i).B r),
    T 1 (fun _ => N) (i (genericPoint Z)) = (N.restr i).curveDeg hr

  recursion : ∀ (M N : HermLB p) (Z : Scheme.{0}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    [IsLocallyNoetherian Z], CharZero Γ(Z, ⊤) → ∀ e : ℕ, topologicalKrullDim Z = (e + 1 : ℕ) →
    ∀ (r : (M.restr i).B.ι → Z.functionFieldˣ) (hr : IsRatSec (M.restr i).B r),
    (N.restr i).ArchIntegrable (M.restr i) e hr ∧
    T (e + 1) (Fin.cons M fun _ => N) (i (genericPoint Z)) =
      ∑ᶠ z, (((M.restr i).div hr).mult z : ℝ) * T e (fun _ => N) (i z) - (N.restr i).archInt (M.restr i) e hr
def PairingExists : Prop := ∀ (X : Scheme.{0}) (p : X ⟶ Sp ℤ) (D : ℕ), IsArithVar p D → SmoothOfRelativeDimension D p →
  ∃ T, IsPairing p T
def Projection : Prop := ∀ (X Y : Scheme.{0}) (p : X ⟶ Sp ℤ) (q : Y ⟶ Sp ℤ) (D E : ℕ),
  IsArithVar p D → SmoothOfRelativeDimension D p → IsArithVar q E → SmoothOfRelativeDimension E q →
  ∀ (π : Y ⟶ X) (hπ : π ≫ p = q) (L : HermLB p) (h : X → ℝ) (h' : Y → ℝ),
    L.IsArithHeight h → (L.pull π hπ).IsArithHeight h' → ∀ (y : Y) (d : ℕ),
      topologicalKrullDim (closure ({y} : Set Y)) = d → topologicalKrullDim (closure ({π y} : Set X)) = d →
      π.residueDegree y ≠ 0 → h' y = (π.residueDegree y : ℝ) * h (π y)
def CyclePairing : Prop := PairingExists ∧ Projection
end GlobalTheory.CompanionTheory.Ar.BGS


