-- Prove2me | Definitions.hex_5c.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PairingMulFirstChern_c515752d704bb60b
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PairingMulFirstChern_c515752d704bb60b
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:17:00.696401+00:00
-- url     : https://prove2.me/theorems/5cecdf18-964f-5213-a113-743318707c0a
-- title:
--   Pairing Mul First Chern
-- statement:
--   Definitions and structural lemmas for Pairing Mul First Chern, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/PairingMulFirstChern.lean

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_36.hex_fa.Thm_GlobalTheory_Vert_firstChernCongr
import Theorems.hex_45.hex_3c.Thm_GlobalTheory_Vert_firstChernTensor
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points
namespace GlobalTheory
structure HeightPairing {X : Scheme.{0}} (p : X ⟶ Sp ℤ) where

  CH : Type

  [ring : CommRing CH]

  c1 : HermLB p → CH

  firstChernCongr : ∀ L M, L.Isometric M → c1 L = c1 M

  firstChernTensor : ∀ L M, c1 (L.tens M) = c1 L + c1 M

  pair : CH →+ (X → ℝ)

  pair_one : ∀ x : X, IsClosed ({x} : Set X) → pair 1 x = Real.log (Nat.card (X.residueField x))

  pairingMulFirstChern : ∀ (Y : Scheme.{0}) (i : Y ⟶ X) [IsClosedImmersion i] [IsIntegral Y] [IsLocallyNoetherian Y] (e : ℕ),
    topologicalKrullDim Y = (e + 1 : ℕ) → ∀ (M N : HermLB p) (r : (M.restr i).B.ι → Y.functionFieldˣ)
    (hr : IsRatSec (M.restr i).B r), pair (c1 N ^ e * c1 M) (i (genericPoint Y)) =
      ∑ᶠ z, (((M.restr i).div hr).mult z : ℝ) * pair (c1 N ^ e) (i z) - (N.restr i).archInt (M.restr i) e hr
attribute [instance] HeightPairing.ring
def Published.HeightPairingExists : Prop :=
  ∀ (X : Scheme.{0}) (p : X ⟶ Sp ℤ) (D : ℕ), CxForm.IsRegVar p D → Nonempty (HeightPairing p)
end GlobalTheory


