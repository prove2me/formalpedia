-- Prove2me | Definitions.hex_30.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_ArchFrame
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_ArchFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:05:26.062109+00:00
-- url     : https://prove2.me/theorems/306b7d79-f9b9-554c-8a19-9ad9fdc6ce41
-- title:
--   Arch Frame
-- statement:
--   Definitions and structural lemmas for Arch Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/ArchFrame.lean

import Mathlib
import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_28.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_RootSumWOff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_3a.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_kp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
namespace UpperTheory.Gal.W2
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} (L : Link D G)
def sgnV (v : InfinitePlace G.F) : ℂ := if v.embedding (L.e (D.ω : D.F)) = D.ρc then 1 else -1
abbrev Arch (G : HTGroup p) : Type := InfinitePlace G.F → Fin G.n → ℂ
def hv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) : ℂ := star y ⬝ᵥ (M *ᵥ x)
structure ArchFrame where
  th : VQ D →+ Arch G
  r : InfinitePlace G.F → ℝ
  r_pos : ∀ v, 0 < r v
  act : ∀ (c : G.C) w v, th (L.rep c w) v = G.psi v c *ᵥ th w v
  form : ∀ u w, ((D.EF.baseChange ℚ u w : ℚ) : ℝ) = ∑ v, r v * (-(sgnV L v) * Complex.I * hv (G.gram v) (th u v) (th w v)).re
  span : Submodule.span ℝ (Set.range th) = ⊤
  dim : Module.finrank ℝ (Arch G) = Module.finrank ℚ (VQ D)
  dimg : Module.finrank ℝ (Arch G) = 2 * D.g
def IsFMat (kp : VQ D ≃+ (Fin G.n → G.F)) (σ : G.C ≃ₐ[G.F] Matrix (Fin G.n) (Fin G.n) G.F) : Prop :=
  ∀ c w, kp (L.rep c w) = σ c *ᵥ kp w
def IsPosJ {n : ℕ} (M J : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) : Prop :=
  J * J = -1 ∧ Jᴴ * M * J = M ∧ ∀ x, x ≠ 0 → 0 < (-s * Complex.I * hv M (J *ᵥ x) x).re
end UpperTheory.Gal.W2


