-- Prove2me | Definitions.hex_33.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PackExOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PackExOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:10:19.398489+00:00
-- url     : https://prove2.me/theorems/338fb6d4-7dd6-560b-a7ae-839f67886667
-- title:
--   Pack Ex Of
-- statement:
--   Definitions and structural lemmas for Pack Ex Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/PackExOf.lean

import Mathlib
import Definitions.hex_0d.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_HodgeTrAt
import Definitions.hex_2f.hex_66.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_IntegOfMem
import Definitions.hex_6d.hex_37.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HeckeTraceSemi
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_MatchTerm_Cl_cong
import Theorems.hex_83.hex_a2.Thm_GlobalTheory_MemLoc_TAct_cong
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
import Theorems.hex_2e.hex_12.Thm_UpperTheory_Gal_CertificateRingHomMap_Cert_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open GlobalTheory.GalV (HTower)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (algSat tw)
open UpperTheory.Gal.TP.Sub (Cl unrPol)
open UpperTheory.Gal.crystallineComparison (heckePol rootPol)
open UpperTheory.Gal.Int.Div (CrysAt PhiKilled HTRichEx JumpsOcc VBase)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.LocalSmoothExtension (Spec IsHExp conjWt epsOf)
namespace UpperTheory.Gal.Int.Geo
def IsFnL {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} (L : Link D G) (N : ℕ) (f : G.GAf → ℂ) : Prop :=
  f ∈ Formalism.UG.Hecke ℂ (L.KN N) ∧ ∀ y, f y ≠ 0 → Integ L y⁻¹
def KSHodge : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (G : HTGroup p) (L : Link D G), Sc D G →
    ∀ lam : (D.F →+* ℂ) → Fin G.n → ℕ, (∀ τ, Antitone (lam τ)) → ∃ k : ℕ,
    ∀ (R : Type) [Field R] [Algebra ℚ R] (gb : GBase D.toG R) (T : KS L gb k) (N : Lv p) (J : Type) (g : J → Mem L N)
      (θ : J → ℂ) (f : G.GAf → ℂ), IsFnL L N.1 f → Spec L lam (L.KN N.1) (fun j => (g j).fn) θ f →
    ∀ τ : R →+* ℂ, τ gb.ρ = D.ρc → (∀ (i : Fin D.a) (c : 𝓞 D.F), τ (gb.t i c) = D.tau i (c : D.F)) →
    ∀ (σ : ℂ ≃+* ℂ) (i₀ : Fin D.a) (h : Fin G.n → ℕ), IsHExp (D.tau i₀) (epsOf D) (conjWt σ lam) h →
    ∀ i, HOcc (bcAlong (T.tower N g) τ) (fun j => σ (θ j)) (h i)
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}
def CongP (ι : Qbar l ≃+* ℂ) (a : ℕ) {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} {L : Link D G} (e : D.F ≃+* E) {N : Lv p}
    {J : Type} (g : J → Mem L N) (θ : J → Qbar l) (κ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (B : Multiset ℂˣ) : Prop :=
  κ.UnrAt w ∧ ∃ (𝔴 : Ideal (𝓞 D.F)) (ϑ : ℕ → Qbar l), IsPl e w 𝔴 ∧ CongGrp g θ 𝔴 ϑ ∧
    HasRoots ι w a ϑ ((algSat a (normV w) B).map (· * ((κ.val w : ℂˣ) : ℂ)⁻¹))
structure Plan (ι : Qbar l ≃+* ℂ) (d : ℕ) (U : Submodule ℂ (UA E a → ℂ)) : Type 1 where
  p : ℕ
  [hp : Fact p.Prime]
  D : Datum p
  G : HTGroup p
  L : Link D G
  sc : Sc D G
  e : D.F ≃+* E
  n_eq : D.n = a
  N : Lv p
  J : Type
  g : J → Mem L N
  θ : J → Qbar l
  κ : HChar E
  m : (E →+* ℂ) → ℤ
  alg : IsAlgPos κ m
  lam : (D.F →+* ℂ) → Fin G.n → ℕ
  anti : ∀ τ, Antitone (lam τ)
  f : G.GAf → ℂ
  fn : IsFnL L N.1 f
  spec : Spec L lam (L.KN N.1) (fun j => (g j).fn) (fun j => ι (θ j)) f
  cong : ∃ X : Finset (HeightOneSpectrum (𝓞 E)), ∀ w, w ∉ X → UsPl d w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → ∀ B, SatU U w B → CongP ι a e g θ κ w B
attribute [instance] Plan.hp
variable {ι : Qbar l ≃+* ℂ} {d : ℕ} {U : Submodule ℂ (UA E a → ℂ)}
def Plan.ExpAt (P : Plan ι d U) (v : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ τ : E →+* ℂ, OverPl ι τ v → ∃ σ : ℂ ≃+* ℂ, (∀ i y, σ (τ (P.e y)) = P.D.tau i y) ∧
    ∀ lam, HasWeightAt U τ lam → ∀ j ∈ GlobalTheory.RoadWGeo.wtJumps lam, ∃ (i₀ : Fin P.D.a) (h : Fin P.G.n → ℕ) (i : Fin P.G.n),
      IsHExp (P.D.tau i₀) (epsOf P.D) (conjWt σ P.lam) h ∧ (h i : ℤ) = j + P.m τ
def Plan.HTFor (P : Plan ι d U) (v : HeightOneSpectrum (𝓞 E)) : Prop :=
  P.κ.UnrAt v ∧ (∃ 𝔴, IsPl P.e v 𝔴 ∧ GoodGrp P.g P.θ 𝔴) ∧ P.ExpAt v
def Plan.CongAll (P : Plan ι d U) (w : HeightOneSpectrum (𝓞 E)) : Prop := ∀ B, SatU U w B → CongP ι a P.e P.g P.θ P.κ w B
end
def PlanEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (a : ℕ), Odd a → ∀ d : ℕ, FieldOK E l d → ∀ x : E, x ^ 2 = -(d : E) →
    ∀ T : Finset (HeightOneSpectrum (𝓞 E)), NonSplitSet T → ∀ w₀ v' : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ w₀.asIdeal → ((l : ℕ) : 𝓞 E) ∈ v'.asIdeal → Apart v' w₀ → OneK x w₀ v' →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 E))) (U : Submodule ℂ (UA E a → ℂ)), AutOffT T U → GlobalTheory.CongW.TyEll E l a w₀ U → SphOffU w₀ S U →
    (∃ B, SatU U v' B) →
    (∃ P : Plan ι d U, P.HTFor v') ∧
    (∀ w, UsPl d w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → (∃ B, SatU U w B) → ∃ P : Plan ι d U, P.HTFor v' ∧ P.CongAll w) ∧
    ∀ w, ((l : ℕ) : 𝓞 E) ∈ w.asIdeal → OneK x w v' → Apart w w₀ → Apart w v' → (∃ B, SatU U w B) →
      (∃ P : Plan ι d U, P.HTFor v' ∧ P.HTFor w) ∧ ∃ P : Plan ι d U, P.HTFor v' ∧ P.CongAll w
structure KSAll : Prop where
  std : StdEx
  ex : KSEx
  nice : KSNice
  good : KSGood
  cong : KSCong
  hodge : KSHodge
end UpperTheory.Gal.Int.Geo
end


