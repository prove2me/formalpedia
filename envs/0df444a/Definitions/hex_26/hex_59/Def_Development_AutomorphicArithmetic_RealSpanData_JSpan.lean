-- Prove2me | Definitions.hex_26.hex_59.Def_Development_AutomorphicArithmetic_RealSpanData_JSpan
-- name    : Development_AutomorphicArithmetic_RealSpanData_JSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:58:44.21024+00:00
-- url     : https://prove2.me/theorems/2659ebe8-f8bf-5819-a879-77b566313e43
-- title:
--   JSpan
-- statement:
--   Definitions and structural lemmas for JSpan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/RealSpanData/JSpan.lean

import Mathlib
import Definitions.hex_17.hex_b0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ComplexUniformizationSigOne
import Definitions.hex_93.hex_ba.Def_Development_AutomorphicArithmetic_RealSpanData_RealData
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix
open IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct Classical ComplexOrder
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKCx GlobalTheory.PELU
attribute [local instance] Over.cartesianMonoidalCategory
open UpperTheory.ComplexUniformization
namespace UpperTheory.ComplexUniformization
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p}
def hatL (p : ℕ) [Fact p.Prime] (Λ : Type) [AddCommGroup Λ] : AddSubgroup (AfP p ⊗[ℚ] (ℚ ⊗[ℤ] Λ)) :=
  AddSubgroup.closure {z | ∃ (a : AfP p) (x : Λ), IsIntAf a ∧ z = a ⊗ₜ ((1 : ℚ) ⊗ₜ x)}
structure PreA {N : ℕ} {ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ} (L : Link D G) (β : G.Cˣ) (X : MP D N ρ) where

  j : X.Dl.La →+ VQ D
  j_inj : Function.Injective j
  j_span : Submodule.span ℚ (Set.range j) = ⊤
  j_lin : ∀ (c : D.O) z, j (c • z) = actQ D c (j z)

  c₀ : ℚ
  c₀_pos : 0 < c₀
  form : ∀ z z', c₀ * (X.Dl.EF z z' : ℚ) = 2 * D.EF.baseChange ℚ (L.rep (β⁻¹ : G.Cˣ) (j z)) (j z')

  g : (AfP p ⊗[ℚ] G.C)ˣ

  ν : (AfP p)ˣ
  ν_int : IsIntAf (ν : AfP p)
  ν_int' : IsIntAf ((ν⁻¹ : (AfP p)ˣ) : AfP p)
  sim : (starT G.star (AfP p) (g : AfP p ⊗[ℚ] G.C)).unop * inC G (AfP p) ((β⁻¹ : G.Cˣ) : G.C) * (g : AfP p ⊗[ℚ] G.C) =
    algebraMap (AfP p) (AfP p ⊗[ℚ] G.C) (algebraMap ℚ (AfP p) c₀ * (ν : AfP p))
  lat : latAf (Set.range j) = (LaHat D).map (actAf L g).toAddMonoidHom
  mark : ∀ l : D.La, ∃ w ∈ latAf (Set.range j), actAf L g (inAf D l) = (1 : AfP p) ⊗ₜ j (X.t l) + N • w
structure PreR {N : ℕ} {ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ} (L : Link D G) (v : InfinitePlace G.F) (β : G.Cˣ)
    (X : MP D N ρ) (j : X.Dl.La →+ VQ D) where

  Pq : VQ D →ₗ[ℚ] (Fin D.g → ℂ)
  Pq_j : ∀ z, Pq (j z) = X.P z

  Jc : ℝ ⊗[ℚ] G.C
  J_eq : ∀ u : ℝ ⊗[ℚ] VQ D, LinearMap.liftBaseChange ℝ Pq (actOn L.rep ℝ Jc u) =
    Complex.I • LinearMap.liftBaseChange ℝ Pq u

  z : Fin G.n → ℂ
  line : G.psiR v Jc *ᵥ z = (if v.embedding (L.e D.ω) = D.ρc then Complex.I else -Complex.I) • z
  pos : 0 < (star z ⬝ᵥ (herm G v β *ᵥ z)).re
end UpperTheory.ComplexUniformization


