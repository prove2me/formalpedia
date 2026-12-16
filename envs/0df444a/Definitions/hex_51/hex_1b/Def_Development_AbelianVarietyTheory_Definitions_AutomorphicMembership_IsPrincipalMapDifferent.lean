-- Prove2me | Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:23:38.837627+00:00
-- url     : https://prove2.me/theorems/511b7946-a332-51d6-b329-29913939f016
-- title:
--   Is Principal Map Different
-- statement:
--   Definitions and structural lemmas for Is Principal Map Different, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsPrincipalMapDifferent.lean

import Mathlib
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAdaptedOfIsLocalRing
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_84.hex_6d.Thm_GlobalTheory_LocM_IsNatMap_isMap
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.GradedPieces GlobalTheory.TotalFrame
namespace GlobalTheory.LocM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
section Graded
variable {Z B : Mdl Y i₀}
def HasCoord (g : Z.X ⟶ B.X) (L : Lat B) {V : B.X.Opens} {n : ℕ} (m : Fin n → Γ(L.N.toMod, V)) {k : Type} [Field k]
    (x : Sp k ⟶ Z.X) (u : Vecs Dw (Y Z.i).t k) (c : ∀ σ, Fin (Dw.mult σ) → Fin n → k) : Prop :=
  ∃ (τ : (Y Z.i).X ⟶ (Y B.i).X) (mu : SABMap (Y Z.i).t (Y B.i).t τ) (h : ⊤ ≤ (x ≫ g) ⁻¹ᵁ V),
    LocM.IsTrans B.i Z.i τ mu ∧ ∀ σ i, ∃ (v : Sp (DualNumber k) ⟶ B.t.G.left) (hv : IsTanAtG B.t (x ≫ g) v),
      v ≫ B.tMap.φ = u σ i ≫ mu.φ ∧ ∀ l, tanEv B.t hv h (L.N.incl.app V (m l)) = c σ i l
variable (Z) in

structure LatChart (L : Lat B) : Type where

  g : Z.X ⟶ B.X

  isMap : IsMap Z B g

  U : Z.X.Opens

  aff : IsAffineOpen U

  V : B.X.Opens

  le : U ≤ g ⁻¹ᵁ V

  n : ℕ

  m : Fin n → Γ(L.N.toMod, V)

  frame : VB.IsFrame m

  c : ∀ σ, Fin (Dw.mult σ) → Fin n → Γ(Z.X, U)

  ext : ∀ σ, ∃ (a : GL (Fin n) Γ(Z.X, U)) (e : Fin (Dw.mult σ) ↪ Fin n), ∀ i l, a (e i) l = c σ i l

  adapted : ∀ (k : Type) [Field k] (x : Sp k ⟶ Z.X), ⊤ ≤ x ⁻¹ᵁ U → Set.range x ⊆ Z.opn →
    ∃ u, Z.FlagAt x u ∧ HasCoord g L m x u fun σ i l => valR x U (c σ i l)
variable (Z) in

def HasLatFlags (L : Lat B) : Prop :=
  (∀ σ, Z.ty σ = Finset.range (Dw.mult σ + 1)) ∧ ∀ x : Z.X, ∃ q : LatChart Z L, x ∈ q.U
variable {L : Lat B}
namespace LatChart
def FrameAt (q : LatChart Z L) {k : Type} [Field k] (x : Sp k ⟶ Z.X) (u : Vecs Dw (Y Z.i).t k) : Prop :=
  ⊤ ≤ x ⁻¹ᵁ q.U ∧ Z.FlagAt x u ∧ HasCoord q.g L q.m x u fun σ i l => valR x q.U (q.c σ i l)
def IsTr (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) (a : Γ(Z.X, q.U ⊓ q'.U)) : Prop :=
  ∀ (k : Type) [Field k] (x : Sp k ⟶ Z.X) (u u' : Vecs Dw (Y Z.i).t k) (d : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → k),
    q.FrameAt x u → q'.FrameAt x u' → (∀ σ, DiagAt (Y Z.i).t (x ≫ Z.π) (u' σ) (u σ) (d σ)) →
      valR x _ a = ∏ σ, ∏ i, d σ i ^ e σ i
open Classical in

def tr (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) : Γ(Z.X, q.U ⊓ q'.U)ˣ :=
  if h : ∃ a : Γ(Z.X, q.U ⊓ q'.U)ˣ, q.IsTr q' e a.val then h.choose else 1
end LatChart
variable (Z L) in

def latLB (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) : LB Z.X := ⟨LatChart Z L, LatChart.U, fun q q' => q.tr q' e⟩
variable (L) in

def Curve.degLat {k : Type} [Field k] (c : Curve k Z.X) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) : ℤ :=
  c.degOf (latLB Z L e)
end Graded
section Descent
def Mdl.SecVal (Q : Mdl Y i₀) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) {U : Q.X.Opens}
    (f : ∀ a, Γ(Q.X, U ⊓ (Q.U a).1)ˣ) {k : Type} [Field k] (x : Sp k ⟶ Q.X) (u : Vecs Dw (Y Q.i).t k) (r : k) : Prop :=
  ⊤ ≤ x ⁻¹ᵁ U ∧ ∃ (a : Fin Q.m) (φ : Γ(Q.X, (Q.U a).1) →+* k) (d : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → k),
    spMap φ ≫ Q.chart a = x ∧ (∀ σ, DiagAt (Y Q.i).t (x ≫ Q.π) ((Q.fr a).bc φ σ) (u σ) (d σ)) ∧
      r = valR x _ (f a).val * ∏ σ, ∏ i, d σ i ^ e σ i
def Mdl.IsAutLB (Q : Mdl Y i₀) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) (N : LB Q.X)
    (f : ∀ i a, Γ(Q.X, N.U i ⊓ (Q.U a).1)ˣ) : Prop :=
  N.IsLB ∧ ∀ (i i' : N.ι) (k : Type) [Field k] (x : Sp k ⟶ Q.X) (u : Vecs Dw (Y Q.i).t k) (r r' : k), Q.FlagAt x u →
    Q.SecVal e (f i) x u r → Q.SecVal e (f i') x u r' → r' = valR x _ (N.g i i').val * r
def Mdl.cst (Z : Mdl Y i₀) (a : Z.i.c.V W) : Γ(Z.X, ⊤) := Z.s.appTop ((Scheme.ΓSpecIso (.of (Z.i.c.V W))).inv a)
instance isPrincipal_map_different {l : Level H} (c : Coeff l) (W : ValuationSubring ℂ) (σ : E →+* ℂ) :
    ((differentIdeal ℤ (𝓞 E)).map (embV c W σ)).IsPrincipal :=
  IsBezout.isPrincipal_of_FG _ (Ideal.FG.map (IsNoetherian.noetherian _) _)
def diffGen {l : Level H} (c : Coeff l) (W : ValuationSubring ℂ) (σ : E →+* ℂ) : c.V W :=
  Submodule.IsPrincipal.generator ((differentIdeal ℤ (𝓞 E)).map (embV c W σ))
def Descends {B : Mdl Y i₀} (Z : Mdl Y i₀) (L : Lat B) (l : Level H) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ)
    (b : (E →+* ℂ) → ℤ) : Prop :=
  HasLatFlags Z L ∧ ∃ (m : ℕ) (Q : Mdl Y i₀) (π : Z.X ⟶ Q.X) (N : LB Q.X) (f : ∀ i a, Γ(Q.X, N.U i ⊓ (Q.U a).1)ˣ),
    0 < m ∧ Q.i.l = l ∧ (∀ σ, Q.ty σ = Finset.range (Dw.mult σ + 1)) ∧ IsMap Z Q π ∧ IsFinite π ∧
    Q.IsAutLB (m • e) N f ∧
    ∀ (q : LatChart Z L) (i : N.ι), ∃ ε : Γ(Z.X, q.U ⊓ π ⁻¹ᵁ N.U i)ˣ,
      ∀ (k : Type) [Field k] (x : Sp k ⟶ Z.X) (u : Vecs Dw (Y Z.i).t k) (τ : (Y Z.i).X ⟶ (Y Q.i).X)
        (mu : SABMap (Y Z.i).t (Y Q.i).t τ) (r : k), q.FrameAt x u → LocM.IsTrans Q.i Z.i τ mu →
        Q.SecVal (m • e) (f i) (x ≫ π) (fun σ a => u σ a ≫ mu.φ) r →
        r * (∏ σ, valR x ⊤ (Z.cst (diffGen Z.i.c W σ)) ^ b σ) ^ m = valR x _ ε.val
end Descent
end GlobalTheory.LocM


