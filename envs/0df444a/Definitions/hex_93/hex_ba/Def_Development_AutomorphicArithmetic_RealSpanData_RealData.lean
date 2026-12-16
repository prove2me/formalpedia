-- Prove2me | Definitions.hex_93.hex_ba.Def_Development_AutomorphicArithmetic_RealSpanData_RealData
-- name    : Development_AutomorphicArithmetic_RealSpanData_RealData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:31:12.007488+00:00
-- url     : https://prove2.me/theorems/93ba94d2-afb9-51e5-989b-4a55c4aaff35
-- title:
--   Real Data
-- statement:
--   Definitions and structural lemmas for Real Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/RealSpanData/RealData.lean

import Mathlib
import Definitions.hex_17.hex_b0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ComplexUniformizationSigOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_98.hex_35.Thm_GlobalTheory_LocTriv_stable
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int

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
namespace UpperTheory.ComplexUniformization
variable {p : ℕ} [Fact p.Prime]
structure MP (D : Datum p) (N : ℕ) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) where

  Dl : PLat D.O D.inv

  t : D.La → Dl.La

  P : Dl.La →+ (Fin D.g → ℂ)
  cls : D.Cls N Dl t
  per : IsPeriod Dl ρ P
def MP.Rel {D : Datum p} {N : ℕ} {ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ} (X X' : MP D N ρ) : Prop :=
  ∃ (w : X.Dl.La ≃ₗ[D.O] X'.Dl.La) (h : (Fin D.g → ℂ) ≃ₗ[ℂ] (Fin D.g → ℂ)),
    IsMarkedIsom N X.Dl X'.Dl X.t X'.t w ∧ ∀ z, X'.P (w z) = h (X.P z)
def TypeAt (D : Datum p) (ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ) : Prop :=
  ∀ c : 𝓞 D.F, (ρ (algebraMap (𝓞 D.F) D.O c)).trace = (D.m : ℂ) * (∑ i, D.tau i (c : D.F) +
    ∑ τ ∈ Finset.univ.filter (fun τ : D.F →+* ℂ => τ (D.ω : D.F) ≠ D.ρc), (D.n : ℂ) * τ (c : D.F) -
    ∑ i, (starRingEnd ℂ) (D.tau i (c : D.F)))
abbrev VP (D : Datum p) : Type := ℚ_[p] ⊗[ℚ] VQ D
variable {D : Datum p} {G : HTGroup p}
def Up (L : Link D G) : Submodule ℚ_[p] (VP D) :=
  LinearMap.ker ((actQ D (algebraMap (𝓞 D.F) D.O D.ω)).baseChange ℚ_[p] - (L.ρp : ℚ_[p]) • LinearMap.id)
structure IsULat (L : Link D G) (Λ : AddSubgroup (Up L)) : Prop where
  int : ∀ (c : ℤ_[p]) (u : Up L), u ∈ Λ → ((c : ℚ_[p]) • u) ∈ Λ
  fg : ∃ S : Finset (Up L), Λ = AddSubgroup.closure {w | ∃ (c : ℤ_[p]), ∃ s ∈ S, w = (c : ℚ_[p]) • s}
  span : ∀ u : Up L, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • u ∈ Λ
  stable : ∀ (c : D.O) (u u' : Up L), u ∈ Λ → (u' : VP D) = (actQ D c).baseChange ℚ_[p] u → u' ∈ Λ
structure PAct (L : Link D G) where

  A : Gr G 1 →* Module.End ℚ_[p] (Up L)
  A_snd : ∀ k k' : Gr G 1, k.2 = k'.2 → A k = A k'
  A_rat : ∀ (y : G.Cˣ × ℚˣ) (u : Up L),
    ((A (inclG G 1 (locC G y)) u : Up L) : VP D) = (L.rep (y.1 : G.C)).baseChange ℚ_[p] u
  A_O : ∀ (k : Gr G 1) (c : D.O) (u u' : Up L), (u' : VP D) = (actQ D c).baseChange ℚ_[p] u →
    ((A k u' : Up L) : VP D) = (actQ D c).baseChange ℚ_[p] (A k u)

  abelian₂ : AddSubgroup (Up L)
  isLat : IsULat L abelian₂
  stab : ∀ k : Gr G 1, abelian₂.map (A k).toAddMonoidHom = abelian₂ ↔ ∀ w, k.2 w ∈ Kres p (G.Fw w) G.n 1
  trans : ∀ Λ, IsULat L Λ → ∃ k : Gr G 1, abelian₂.map (A k).toAddMonoidHom = Λ
def latAf (S : Set (VQ D)) : AddSubgroup (AfP p ⊗[ℚ] VQ D) :=
  AddSubgroup.closure {w | ∃ (c : AfP p), ∃ u ∈ S, IsIntAf c ∧ w = c ⊗ₜ u}
def lattice₂ (S : Set (VQ D)) : AddSubgroup (VP D) :=
  AddSubgroup.closure {w | ∃ (c : ℤ_[p]), ∃ u ∈ S, w = (c : ℚ_[p]) ⊗ₜ u}
def actAf (L : Link D G) (g : (AfP p ⊗[ℚ] G.C)ˣ) : Module.End (AfP p) (AfP p ⊗[ℚ] VQ D) :=
  actOn L.rep (AfP p) (g : AfP p ⊗[ℚ] G.C)
structure RealData {N : ℕ} {ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ} (L : Link D G) (A : PAct L)
    (v : InfinitePlace G.F) (β : G.Cˣ) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (X : MP D N ρ) (a : Dat G v β) where

  j : X.Dl.La →+ VQ D
  j_inj : Function.Injective j
  j_span : Submodule.span ℚ (Set.range j) = ⊤
  j_lin : ∀ (c : D.O) z, j (c • z) = actQ D c (j z)

  c₀ : ℚ
  c₀_pos : 0 < c₀
  form : ∀ z z', c₀ * (X.Dl.EF z z' : ℚ) = 2 * D.EF.baseChange ℚ (L.rep (β⁻¹ : G.Cˣ) (j z)) (j z')
  lat : latAf (Set.range j) = (LaHat D).map (actAf L (x⁻¹ * a.1.1.1.1)).toAddMonoidHom
  mark : ∀ l : D.La, ∃ w ∈ latAf (Set.range j),
    actAf L (x⁻¹ * a.1.1.1.1) (inAf D l) = (1 : AfP p) ⊗ₜ j (X.t l) + N • w
  mult : ∃ u : (AfP p)ˣ, IsIntAf (u : AfP p) ∧ IsIntAf ((u⁻¹ : (AfP p)ˣ) : AfP p) ∧
    ((uSimR (AfP p) a.1.1 : (AfP p)ˣ) : AfP p) = algebraMap ℚ (AfP p) c₀ * u * t
  latp : (lattice₂ (Set.range j)).comap (Up L).subtype.toAddMonoidHom = A.abelian₂.map (A.A a.1.2).toAddMonoidHom
  multp : ‖(((a.1.2.1 : GL (Fin 1) (Qr p 1)).val 0 0 : Qr p 1) : PadicAlgCl p)‖ = ‖((c₀ : ℚ) : ℚ_[p])‖

  Pq : VQ D →ₗ[ℚ] (Fin D.g → ℂ)
  Pq_j : ∀ z, Pq (j z) = X.P z

  Jc : ℝ ⊗[ℚ] G.C
  J_eq : ∀ u : ℝ ⊗[ℚ] VQ D, LinearMap.liftBaseChange ℝ Pq (actOn L.rep ℝ Jc u) =
    Complex.I • LinearMap.liftBaseChange ℝ Pq u
  line : G.psiR v Jc *ᵥ a.2.1 = (if v.embedding (L.e D.ω) = D.ρc then Complex.I else -Complex.I) • a.2.1
def Realizes {N : ℕ} {ρ : D.O →+* Matrix (Fin D.g) (Fin D.g) ℂ} (L : Link D G) (A : PAct L)
    (v : InfinitePlace G.F) (P : Form G) (X : MP D N ρ) (a : Dat G v P.β) : Prop :=
  Nonempty (RealData L A v P.β P.trivAf.choose P.trivAf.choose_spec.choose X a)
abbrev FSame (L : Link D G) (N : ℕ) (v : InfinitePlace G.F) (P : Form G) (a b : Dat G v P.β) : Prop :=
  Same G v P.β P.trivAf.choose P.trivAf.choose_spec.choose P.trivAf.choose_spec.choose_spec (L.KN N) (KpOne G) a b
end UpperTheory.ComplexUniformization


