-- Prove2me | Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T19:21:36.318727+00:00
-- url     : https://prove2.me/theorems/0ca399cd-0916-55ac-90b7-7f8228bffd06
-- title:
--   Is L2 On Diagonal Of Is L2 Metric
-- statement:
--   Definitions and structural lemmas for Is L2 On Diagonal Of Is L2 Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsL2OnDiagonalOfIsL2Metric.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_10.hex_2a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTorsionFormWithPoint_2137add7c40a5a9d
import Definitions.hex_16.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CharChPartZero_10787869fc9fde81
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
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
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat transl IsFactor IsMetric)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points (PtsOver)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm (IsRegVar BottChern ArChow hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (om0)
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
namespace GlobalTheory.TorsionForm
variable {k : Type} [CommRing k] {S : Scheme.{0}} {p : S ⟶ Sp k} {σ : k →+* ℂ} {A : Over S}
  {g D : ℕ}
def cot (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) (W : A.left.Opens) (f : Γ(A.left, W)) (v : V D) :
    Fin g → ℂ := fun a => fderiv ℂ (fun z => ev (A.hom ≫ p) σ W f (ex (v, z))) 0 (Pi.single a 1)
def IsPeriodChart [GrpObj A] (h : VMetric p (omega A) g) (c : AlgChart p σ D)
    (τ : V D → Matrix (Fin g) (Fin g) ℂ) (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) : Prop :=
  IsPeriodMap c.e.target τ ∧ IsHolTo (cov c.e.target g) (fun P => (ex P).1) ∧ ∀ v ∈ c.e.target,
    (∀ z, (ex (v, z)).1 ≫ A.hom = (c.e.symm v).1) ∧
    (∀ z w, ∀ x y : Over.mk (c.e.symm v).1 ⟶ A, x.left = (ex (v, z)).1 → y.left = (ex (v, w)).1 →
      (x * y).left = (ex (v, z + w)).1) ∧
    (∀ x : Over.mk (c.e.symm v).1 ⟶ A, ∃ z, x.left = (ex (v, z)).1) ∧
    (∀ z, (ex (v, z)).1 = (c.e.symm v).1 ≫ unitSec A ↔ ∃ l ∈ stdLat g, z = per (τ v) l) ∧
    ∀ (U : S.Opens) (W : A.left.Opens) (hU : U ≤ unitSec A ⁻¹ᵁ W) (f f' : Γ(A.left, W)),
      c.e.symm v ∈ ptsIn p σ U → (h.met σ).form (dUnit A hU f) (dUnit A hU f') (c.e.symm v) =
        HermFrame.form ((2 : ℂ) • imPart τ v) (cot ex W f v) (cot ex W f' v)
def IsFramed (L : HermLB (A.hom ≫ p)) (B : Set (V D)) (τ : V D → Matrix (Fin g) (Fin g) ℂ)
    (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) (j : Fl g → Pt (V D) g → ℂ) (m : Pt (V D) g → ℝ) : Prop :=
  ∃ fr : L.B.ι → Pt (V D) g → ℂ, ∀ i,
    DifferentiableOn ℂ (fr i) (cov B g ∩ ex ⁻¹' ptsIn _ σ (L.B.U i)) ∧
    ∀ P ∈ cov B g, ex P ∈ ptsIn _ σ (L.B.U i) → fr i P ≠ 0 ∧
      (∀ i', ex P ∈ ptsIn _ σ (L.B.U i') → fr i P = gv _ σ L.B i i' (ex P) * fr i' P) ∧
      m P = ‖fr i P‖ ^ 2 * Real.exp (-(L.φ σ).φ i (ex P)) ∧
      ∀ l ∈ stdLat g, fr i P = j l P * fr i (transl τ l P)
def IsL2OnDiagonal (L : HermLB (A.hom ≫ p)) (M : HermLB p)
    (ψ : toMod M.B ≅ (Scheme.Modules.pushforward A.hom).obj (toMod L.B)) (c : AlgChart p σ D)
    (τ : V D → Matrix (Fin g) (Fin g) ℂ) (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) : Prop :=
  ∀ v ∈ c.e.target, ∀ (U : S.Opens) (s : Γ(toMod M.B, U)), c.e.symm v ∈ ptsIn p σ U →
    ((VMetric.ofLB M).met σ).form s s (c.e.symm v) = ((2 * π : ℂ) ^ g)⁻¹ *
      ∫ x in Icc (0 : Fl g) 1, ((VMetric.ofLB L).met σ).form (V := A.hom ⁻¹ᵁ U)
        (ψ.hom.app U s) (ψ.hom.app U s) (ex (v, per (τ v) x))
def IsTopForm (ρ : ∀ σ : k →+* ℂ, AlgChart p σ 1 → CxPts p σ → ℝ) (I : ℝ) : Prop :=
  (∀ σ (c : AlgChart p σ 1), ContDiffOn ℝ ∞ (ρ σ c ∘ c.e.symm) c.e.target ∧
    ∀ c' : AlgChart p σ 1, ∀ y ∈ c.e.source, y ∈ c'.e.source →
      ρ σ c y = ‖ChartGlue.transDet c.e c'.e y‖ ^ 2 * ρ σ c' y) ∧
  (∀ σ (ε : ℤˣ), ChartGlue.glueMeas (fun c : AlgChart p σ 1 => c.e)
    (fun c y => ENNReal.ofReal ((ε : ℤ) * ρ σ c y)) univ ≠ ⊤) ∧
  I = ∑ᶠ σ, ∑ ε : ℤˣ, ((ε : ℤ) : ℝ) * (ChartGlue.glueMeas (fun c : AlgChart p σ 1 => c.e)
    (fun c y => ENNReal.ofReal ((ε : ℤ) * ρ σ c y)) univ).toReal
def curveForm (t ρ : ℝ) : Ext (1 + 1) := fun I =>
  if I = ∅ then t else if I = Finset.univ then Complex.I / 2 * ρ else 0
def rOne : ℝ := (2 * deriv riemannZeta (-1) + riemannZeta (-1)).re
def ChartsExist : Prop :=
  ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k), IsRegSurf p → ∀ (P : PPAS S)
    (h : VMetric p (omega P.A) P.g), P.IsDualRiemann (1 / 2) h → ∀ (L : HermLB (P.A.hom ≫ p))
    (σ : k →+* ℂ) (y : CxPts p σ), ∃ (c : AlgChart p σ 1) (τ : V 1 → Matrix (Fin P.g) (Fin P.g) ℂ)
      (ex : Pt (V 1) P.g → CxPts (P.A.hom ≫ p) σ) (j : Fl P.g → Pt (V 1) P.g → ℂ)
      (m : Pt (V 1) P.g → ℝ), y ∈ c.e.source ∧ IsPeriodChart h c τ ex ∧
        IsFramed L c.e.target τ ex j m ∧ IsDatum c.e.target τ (stdLat P.g) j m
section Global
variable {D' r : ℕ}
def IsUnifChart (c : AlgChart p σ D) (τ : V D → Matrix (Fin g) (Fin g) ℂ)
    (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) : Prop :=
  IsPeriodMap c.e.target τ ∧ IsHolTo (cov c.e.target g) (fun P => (ex P).1) ∧ ∀ v ∈ c.e.target,
    (∀ z, (ex (v, z)).1 ≫ A.hom = (c.e.symm v).1) ∧
    (∀ y : CxPts (A.hom ≫ p) σ, y.1 ≫ A.hom = (c.e.symm v).1 → ∃ z, ex (v, z) = y) ∧
    ∀ z w, ex (v, z) = ex (v, w) ↔ ∃ l ∈ stdLat g, z = w + per (τ v) l
def IsFlatOn (h' : IsRegVar (A.hom ≫ p) D') (Ω : (h'.atlas σ).Fld) (B : Set (V D))
    (τ : V D → Matrix (Fin g) (Fin g) ℂ) (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) : Prop :=
  ∀ P ∈ cov B g, ∀ x : (h'.atlas σ).Pt, x.pt = ex P → ∀ v w : Pt (V D) g,
    eval₂ (Ω x) (fderiv ℂ (x.ch ∘ ex) P v) (fderiv ℂ (x.ch ∘ ex) P w) = om0 τ P ![v, w]
def fibForm (h : IsRegVar p D) (h' : IsRegVar (A.hom ≫ p) D') (Ω₀ : (h'.atlas σ).Fld) (κ : (h.atlas σ).Fld) :
    (h'.atlas σ).Fld :=
  Ω₀ + (h.atlas σ).pullback (h'.atlas σ) (PtsOver.map A.hom rfl _) κ
variable (g) in

def IsFlatFibration (h : IsRegVar p D) (h' : IsRegVar (A.hom ≫ p) D') (Ω₀ : (h'.atlas σ).Fld)
    (κ : (h.atlas σ).Fld) : Prop :=
  (h.atlas σ).IsRealForm 1 κ ∧ (h'.atlas σ).IsRealForm 1 (fibForm h h' Ω₀ κ) ∧
    (h'.atlas σ).del (fibForm h h' Ω₀ κ) = 0 ∧ (h'.atlas σ).dbar (fibForm h h' Ω₀ κ) = 0 ∧
    ∀ y : CxPts p σ, ∃ (c : AlgChart p σ D) (τ : V D → Matrix (Fin g) (Fin g) ℂ)
      (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ),
      y ∈ c.e.source ∧ IsUnifChart c τ ex ∧ IsFlatOn h' Ω₀ c.e.target τ ex
def cotAt (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) (W : A.left.Opens) (f : Γ(A.left, W)) (P : Pt (V D) g) :
    Fin g → ℂ := fun a => fderiv ℂ (fun z => ev (A.hom ≫ p) σ W f (ex (P.1, z))) P.2 (Pi.single a 1)
def IsFibreMetric (m : VMetric (A.hom ≫ p) (relCot A.hom) g) (B : Set (V D))
    (τ : V D → Matrix (Fin g) (Fin g) ℂ) (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) : Prop :=
  ∀ P ∈ cov B g, ∀ (W : A.left.Opens) (f f' : Γ(A.left, W)), ex P ∈ ptsIn _ σ W →
    (m.met σ).form (dRel A.hom W f) (dRel A.hom W f') (ex P) =
      HermFrame.form ((2 : ℂ) • imPart τ P.1) (cotAt ex W f P) (cotAt ex W f' P)
def IsL2Metric (L : HermLB (A.hom ≫ p)) (M : HermVB p r)
    (ψ : M.E ≅ (Scheme.Modules.pushforward A.hom).obj (toMod L.B)) (c : AlgChart p σ D)
    (τ : V D → Matrix (Fin g) (Fin g) ℂ) (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) : Prop :=
  ∀ v ∈ c.e.target, ∀ (U : S.Opens) (s t : Γ(M.E, U)), c.e.symm v ∈ ptsIn p σ U →
    (M.h.met σ).form s t (c.e.symm v) = ((2 * π : ℂ) ^ g)⁻¹ *
      ∫ x in Icc (0 : Fl g) 1, ((VMetric.ofLB L).met σ).form (V := A.hom ⁻¹ᵁ U)
        (ψ.hom.app U s) (ψ.hom.app U t) (ex (v, per (τ v) x))
variable (g) in

def IsTorsionOn (h : IsRegVar p D) (h' : IsRegVar (A.hom ≫ p) D') (Ω₀ : (h'.atlas σ).Fld)
    (κ : (h.atlas σ).Fld) (L : HermLB (A.hom ≫ p)) (T : ℕ → (h.atlas σ).Fld) : Prop :=
  (∀ i, (h.atlas σ).IsRealForm i (T i)) ∧ ∀ (c : AlgChart p σ D) (τ : V D → Matrix (Fin g) (Fin g) ℂ)
    (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ) (j : Fl g → Pt (V D) g → ℂ) (m : Pt (V D) g → ℝ),
    IsUnifChart c τ ex → IsFlatOn h' Ω₀ c.e.target τ ex → IsFramed L c.e.target τ ex j m →
    ∀ v ∈ c.e.target, IsTorsionFormWith τ (stdLat g) j m coordVec v (hermMat ((h.atlas σ).loc κ c v))
      ((bas D).repr ((h.atlas σ).loc (∑ i ∈ Finset.range (D + 1), T i) c v))
end Global
end GlobalTheory.TorsionForm
namespace GlobalTheory.Published
open GlobalTheory.TorsionForm MvPolynomial
def BismutKoehlerTorsion : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (g n : ℕ) (B : Set E)
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (M : Submodule ℤ (Fl g)) (j : Fl g → Pt E g → ℂ)
    (h : Pt E g → ℝ), IsDatum B τ M j h → (∀ b ∈ B, IsAcyclicAt τ M j h b) → ∀ β : Fin n → E,
    ∃ T : E → Ext (n + n), ContDiffOn ℝ ∞ T B ∧ ∀ b ∈ B,
      (∀ T', IsTorsionForm τ M j h β b T' ↔ T' = T b) ∧
      (∀ I, (I.filter (·.val < n)).card ≠ (I.filter (n ≤ ·.val)).card → T b I = 0) ∧
      (T b ∅).im = 0 ∧
      ∀ i l : Fin n, T b {l.castAdd n, i.natAdd n} = -star (T b {i.castAdd n, l.natAdd n})
def ArithRiemannRochAbelian : Prop :=
  ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) [IsIntegral S], IsRegSurf p →
  ∀ (A : Over S) [GrpObj A] [IsIntegral A.left] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → IsArithVar (A.hom ≫ p) (g + 1) →
  ∀ (h : VMetric p (omega A) g) (H : h.IsCInf) (L : HermLB (A.hom ≫ p)), Out.RelAmple A L.B →
  ∀ (M : HermLB p) (ψ : toMod M.B ≅ (Scheme.Modules.pushforward A.hom).obj (toMod L.B)),
    (∀ σ (y : CxPts p σ), ∃ (c : AlgChart p σ 1) (τ : V 1 → Matrix (Fin g) (Fin g) ℂ)
      (ex : Pt (V 1) g → CxPts (A.hom ≫ p) σ),
      y ∈ c.e.source ∧ IsPeriodChart h c τ ex ∧ IsL2OnDiagonal L M ψ c τ ex) →
  ∃ (t : ∀ σ : k →+* ℂ, CxPts p σ → ℝ) (ρ : ∀ σ : k →+* ℂ, AlgChart p σ 1 → CxPts p σ → ℝ) (I : ℝ),
    (∀ σ y, CInfAt (t σ) y) ∧ IsTopForm ρ I ∧
    (∀ σ (c : AlgChart p σ 1) (τ : V 1 → Matrix (Fin g) (Fin g) ℂ)
      (ex : Pt (V 1) g → CxPts (A.hom ≫ p) σ) (j : Fl g → Pt (V 1) g → ℂ) (m : Pt (V 1) g → ℝ),
      IsPeriodChart h c τ ex → IsFramed L c.e.target τ ex j m → ∀ y ∈ c.e.source,
        IsTorsionForm τ (stdLat g) j m ![EuclideanSpace.single 0 1] (c.e y)
          (curveForm (t σ y) (ρ σ c y))) ∧
    ∀ (N : HermLB p) (Ψ Φ : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ),
      IsArFun ![M, VMetric.det H, N] 1 Ψ →
      IsArFun ![L, (VMetric.det H).pull A.hom rfl, N.pull A.hom rfl] (g + 1) Φ →
      Ψ (X 0 * X 2) - chInt N 1 t / 2 =
        Φ (X 0 ^ (g + 1) * X 2) / (g + 1).factorial - Ψ (X 1 * X 2) / 2 ∧
      ∀ (fl : Vert.Flag (omega A) g) (a : ℝ), VMetric.IsFlagCh2 H fl a →
        Ψ (X 0 ^ 2) / 2 - I / 2 =
          Φ (X 0 ^ (g + 2)) / (g + 2).factorial - Φ (X 0 ^ (g + 1) * X 1) / (2 * (g + 1).factorial) +
            Ψ (X 1 ^ 2) / 8 - a / 12 + rOne / 2 * gdeg (VMetric.det H) 1
def BismutKoehlerTorsionWith : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (g n : ℕ) (B : Set E)
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (M : Submodule ℤ (Fl g)) (j : Fl g → Pt E g → ℂ)
    (h : Pt E g → ℝ), IsDatum B τ M j h → (∀ b ∈ B, IsAcyclicAt τ M j h b) →
    ∀ κ : E → E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ, IsClosedHerm B κ → ∀ β : Fin n → E,
    ∃ T : E → Ext (n + n), ContDiffOn ℝ ∞ T B ∧ ∀ b ∈ B,
      (∀ T', IsTorsionFormWith τ M j h β b (of fun i l => κ b (β i) (β l)) T' ↔ T' = T b) ∧
      (∀ I, (I.filter (·.val < n)).card ≠ (I.filter (n ≤ ·.val)).card → T b I = 0) ∧
      (T b ∅).im = 0 ∧
      ∀ i l : Fin n, T b {l.castAdd n, i.natAdd n} = -star (T b {i.castAdd n, l.natAdd n})
def BismutKoehlerGlobal : Prop :=
  ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) (D : ℕ) (h : IsRegVar p D) (A : Over S) (D' : ℕ)
    (h' : IsRegVar (A.hom ≫ p) D') (g : ℕ), SmoothOfRelativeDimension g A.hom →
    ∀ L : HermLB (A.hom ≫ p), IsRelAcyclic (A.hom ≫ p) A.hom L.B →
    ∀ (σ : k →+* ℂ) (Ω₀ : (h'.atlas σ).Fld) (κ : (h.atlas σ).Fld), IsFlatFibration g h h' Ω₀ κ →
    ∃ T, IsTorsionOn g h h' Ω₀ κ L T
def TorsionAnomaly : Prop :=
  ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) (D : ℕ) (h : IsRegVar p D) (A : Over S) (D' : ℕ)
    (h' : IsRegVar (A.hom ≫ p) D') (g : ℕ), SmoothOfRelativeDimension g A.hom →
    ∀ L : HermLB (A.hom ≫ p), IsRelAcyclic (A.hom ≫ p) A.hom L.B →
    ∀ (σ : k →+* ℂ) (Ω₀ : (h'.atlas σ).Fld) (κ κ' : (h.atlas σ).Fld), IsFlatFibration g h h' Ω₀ κ →
    IsFlatFibration g h h' Ω₀ κ' → ∀ T T', IsTorsionOn g h h' Ω₀ κ L T → IsTorsionOn g h h' Ω₀ κ' L T' →
    ∀ i, (h.atlas σ).IsExact (T i - T' i)
def GilletRoesslerSoule : Prop :=
  ∃ B : BottChern, ∀ (k : Type) [CommRing k], ∃ (C : ArChow B k) (P : C.Push),
    ∀ (S : Scheme.{0}) (p : S ⟶ Sp k) (D : ℕ) (h : IsRegVar p D) (A : Over S) (D' : ℕ)
      (h' : IsRegVar (A.hom ≫ p) D') (g : ℕ), SmoothOfRelativeDimension g A.hom →
    ∀ (hs : IsGenSmooth (A.hom ≫ p) A.hom) (Ω₀ : h'.Fld) (κ : h.Fld),
      (∀ σ, IsFlatFibration g h h' (Ω₀ σ) (κ σ)) → h'.IsArForm 1 (fun σ => fibForm h h' (Ω₀ σ) (κ σ)) →
      (∀ σ x, (hermMat (fibForm h h' (Ω₀ σ) (κ σ) x)).PosDef) →
    ∀ (m : VMetric (A.hom ≫ p) (relCot A.hom) g) (H : m.IsCInf) (L : HermLB (A.hom ≫ p)),
      IsRelAcyclic (A.hom ≫ p) A.hom L.B →
    ∀ (r : ℕ) (M : HermVB p r) (ψ : M.E ≅ (Scheme.Modules.pushforward A.hom).obj (toMod L.B)),
      (∀ σ (y : CxPts p σ), ∃ (c : AlgChart p σ D) (τ : V D → Matrix (Fin g) (Fin g) ℂ)
        (ex : Pt (V D) g → CxPts (A.hom ≫ p) σ), y ∈ c.e.source ∧ IsUnifChart c τ ex ∧
          IsFlatOn h' (Ω₀ σ) c.e.target τ ex ∧ IsFibreMetric m c.e.target τ ex ∧ IsL2Metric L M ψ c τ ex) →
    ∃ T T' : ℕ → h.Fld, (∀ σ, IsTorsionOn g h h' (Ω₀ σ) (κ σ) L fun i => T i σ) ∧
      (∀ i, h.IsArForm i (T' i) ∧ ∀ σ, (h.atlas σ).IsExact (T i σ - T' i σ)) ∧
      (C.ring h).ch M - (C.ring h).a (∑ i ∈ Finset.range (D + 1), T' i) =
        P.push h h' A.hom rfl hs ((C.ring h').td (HermVB.dual ⟨_, m, H⟩) *
          (1 - (C.ring h').a ((C.ring h').rForm (HermVB.dual ⟨_, m, H⟩))) * (C.ring h').ch (.ofLB L))
def AmpleVanishing : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Over (Sp K)) [GrpObj A], IsAbelianScheme A →
    ∀ L : LB A.left, L.IsLB → Out.RelAmple A L → IsRelAcyclic A.hom A.hom L
def ArithRiemannRoch : Prop :=
  BismutKoehlerTorsion ∧ BismutKoehlerTorsionWith ∧ BismutKoehlerGlobal ∧ TorsionAnomaly ∧ GilletRoesslerSoule ∧
    AmpleVanishing
end GlobalTheory.Published


