-- Prove2me | Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:44:51.390022+00:00
-- url     : https://prove2.me/theorems/8c1f380c-c011-5585-b624-32650beda6f7
-- title:
--   Inter Poly Prod Sum
-- statement:
--   Definitions and structural lemmas for Inter Poly Prod Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/InterPolyProdSum.lean

import Mathlib
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_89.hex_cd.Thm_GlobalTheory_FlagBundle_Fr_nonempty
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open scoped Matrix ComplexOrder
namespace GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F) {κ : Type} (Δ : κ → Y.Dv)
open Classical in

def interPoly : MvPolynomial κ ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials κ ℝ).constr ℝ fun d =>
    if h : ∃ s : Fin Y.dim → κ, ∑ i, Finsupp.single (s i) 1 = d then (Y.inter (Δ ∘ h.choose) : ℝ) else 0
end GlobalTheory.ProjVar.Var
namespace GlobalTheory.GoodMetric
section Forms
variable {n : ℕ} {r : Type} [Fintype r] [DecidableEq r]
def topCoeff (P : MvPolynomial (Fin n × Fin n) ℂ) : ℂ :=
  ∑ w : Equiv.Perm (Fin n), ((Equiv.Perm.sign w : ℤ) : ℂ) * coeff (∑ a, Finsupp.single (a, w a) 1) P
abbrev coordVec (a : Fin n) : V n := EuclideanSpace.single a 1
def curvPoly (G : V n → Matrix r r ℂ) (v : V n) : Matrix r r (MvPolynomial (Fin n × Fin n) ℂ) :=
  Matrix.of fun i j => ∑ a, ∑ b, C (curv G v (coordVec a) (coordVec b) i j) * X (a, b)
def chernPoly (G : V n → Matrix r r ℂ) (v : V n) (k : ℕ) : MvPolynomial (Fin n × Fin n) ℂ :=
  (Matrix.charpolyRev (-curvPoly G v)).coeff k
def chernTop {ι : Type} {m : ι → ℕ} (R : MvPolynomial (ι × ℕ) ℝ) (G : V n → Mat m ℂ) (v : V n) : ℝ :=
  (Real.pi ^ n)⁻¹ * (topCoeff (aeval (fun x : ι × ℕ => chernPoly (fun u => G u x.1) v x.2) R)).re
def poinWt (S : Finset (Fin n)) (v : V n) (a : Fin n) : ℝ := if a ∈ S then ‖v a‖ * |Real.log ‖v a‖| else 1
structure GoodBound (S : Finset (Fin n)) (c : ℝ) (N : ℕ) (G : V n → Matrix r r ℂ) (v : V n) : Prop where
  entry : ∀ i j, ‖G v i j‖ ≤ c * (∑ a ∈ S, |Real.log ‖v a‖|) ^ N
  det : ‖(G v).det‖⁻¹ ≤ c * (∑ a ∈ S, |Real.log ‖v a‖|) ^ N
  form : ∀ a i j, ‖conn G v (coordVec a) i j‖ * poinWt S v a ≤ c
  dbar : ∀ a b i j, ‖curv G v (coordVec a) (coordVec b) i j‖ * (poinWt S v a * poinWt S v b) ≤ c
  del : ∀ a b i j, ‖(mdel (fun u => conn G u (coordVec b)) v (coordVec a) -
    mdel (fun u => conn G u (coordVec a)) v (coordVec b)) i j‖ * (poinWt S v a * poinWt S v b) ≤ c
end Forms
variable {F : Type} [Field F] {ι : Type} {m : ι → ℕ}
section Metric
variable {X : Var F} {σ : F →+* ℂ}
def IsHoloChart (e : OpenPartialHomeomorph (CxPts X.str σ) (V X.dim)) : Prop :=
  ∀ (W : X.X.Opens) (f : Γ(X.X, W)),
    DifferentiableOn ℂ (ev X.str σ W f ∘ e.symm) (e.target ∩ e.symm ⁻¹' ptsIn X.str σ W)
variable (E : Fr (ratOf X) m 0) (O : X.X.Opens) (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ)
structure IsMetricOn : Prop where
  posDef : ∀ y ∈ ptsIn X.str σ O, ∀ A ∈ E.S (under y), ∀ τ, (H A y τ).PosDef
  smooth : ∀ y ∈ ptsIn X.str σ O, ∀ A ∈ E.S (under y), ∀ τ i j,
    CInfAt (fun z => (H A z τ i j).re) y ∧ CInfAt (fun z => (H A z τ i j).im) y
  trans : ∀ y ∈ ptsIn X.str σ O, ∀ A ∈ E.S (under y), ∀ A' ∈ E.S (under y), ∀ τ,
    H A' y τ = (A' * A⁻¹).map (ratVal · y) τ * H A y τ * ((A' * A⁻¹).map (ratVal · y) τ)ᴴ
def IsGood : Prop :=
  ∀ y ∉ ptsIn X.str σ O, ∃ (e : OpenPartialHomeomorph (CxPts X.str σ) (V X.dim)) (S : Finset (Fin X.dim)),
    IsHoloChart e ∧ y ∈ e.source ∧ (∀ a ∈ S, e y a = 0) ∧ (∀ z ∈ e.source, z ∉ ptsIn X.str σ O ↔ ∃ a ∈ S, e z a = 0) ∧
      ∃ A ∈ E.S (under y), ∃ (c : ℝ) (N : ℕ), ∀ᶠ z in 𝓝[ptsIn X.str σ O] y, ∀ τ,
        GoodBound S c N (fun v => H A (e.symm v) τ) (e z)
def chernTopPart (R : MvPolynomial (ι × ℕ) ℝ) (ε : ℤˣ) : Measure (CxPts X.str σ) :=
  glueMeas (fun c : AlgChart X.str σ X.dim => c.e) fun c y =>
    ENNReal.ofReal ((ε : ℤ) * chernTop R (fun v => H (E.nonempty (under y)).choose (c.e.symm v)) (c.e y))
def HasChernIntegral (R : MvPolynomial (ι × ℕ) ℝ) (t : ℝ) : Prop :=
  (∀ ε, chernTopPart E H R ε (ptsIn X.str σ O) ≠ ⊤) ∧
    (chernTopPart E H R 1).real (ptsIn X.str σ O) - (chernTopPart E H R (-1)).real (ptsIn X.str σ O) = t
end Metric
abbrev Root (m : ι → ℕ) : Type := Σ τ, Fin (m τ)
def IsGraded {Y : Var F} (E' : Fr (ratOf Y) m m) (gr : Root m → Y.Dv) : Prop :=
  ∃ B ∈ E'.S (genericPoint Y.X), ∀ (y : Y.X) (x : Root m), ∃ A ∈ E'.S y, ∃ t : Y.Fnˣ,
    (B * A⁻¹) x.1 x.2 x.2 = t ∧ (gr x).IsEqn y t
variable (m)
def chernRoots : MvPolynomial (ι × ℕ) ℝ →ₐ[ℝ] MvPolynomial (Root m) ℝ :=
  aeval fun x => rename (Sigma.mk x.1) (esymm (Fin (m x.1)) ℝ x.2)
variable [Fintype ι]
def fibrePoint : MvPolynomial (Root m) ℝ := ∏ x : Root m, (-X x) ^ (m x.1 - 1 - x.2)
def rootDiscr : MvPolynomial (Root m) ℝ :=
  ∏ τ, ∏ j : Fin (m τ), ∏ i ∈ Finset.Iio j, (X ⟨τ, j⟩ - X ⟨τ, i⟩)
variable {m} in
open Classical in

def antisymm (Q : MvPolynomial (Root m) ℝ) : MvPolynomial (Root m) ℝ :=
  ∑ w : ∀ τ, Equiv.Perm (Fin (m τ)),
    ((∏ τ, Equiv.Perm.sign (w τ) : ℤˣ) : ℤ) • rename (fun x : Root m => (⟨x.1, w x.1 x.2⟩ : Root m)) Q
end GlobalTheory.GoodMetric


