-- Prove2me | Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:12:26.87097+00:00
-- url     : https://prove2.me/theorems/eb36f0bc-de39-56c8-9234-734591586497
-- title:
--   Sigma Finite Parameter Product Measure
-- statement:
--   Definitions and structural lemmas for Sigma Finite Parameter Product Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SigmaFiniteParameterProductMeasure.lean

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.ColumnSplitting
variable {D : D7} {n t : ℕ} {B W : HSp D}
def c1 (hn : W.rank + t = n) {a : ℕ} (U : Mx D a n) : Mx D a W.rank :=
  U.submatrix id fun j => finCongr hn (Fin.castAdd t j)
def c2 (hn : W.rank + t = n) {a : ℕ} (U : Mx D a n) : Mx D a t :=
  U.submatrix id fun j => finCongr hn (Fin.natAdd W.rank j)
def ww (W : HSp D) (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E) (h : GA D W) : Mx D W.rank W.rank :=
  mm (mt W h⁻¹) (rat x₀)
def ac (V : HSp D) {a b : ℕ} (g : GA D V) (z : Mx D V.rank a × Mx D V.rank b) : Mx D V.rank a × Mx D V.rank b :=
  (mm (mt V g) z.1, mm (mt V g) z.2)
abbrev Par (D : D7) (n t : ℕ) (W : HSp D) : Type := GA D W × Mx D t n × Mx D W.rank t
def zp (d : HypDec B W t) (hn : W.rank + t = n) (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E) (p : Par D n t W) :
    Mx D B.rank W.rank × Mx D B.rank t :=
  (mm d.jX (c1 hn p.2.1) + mm d.j0 (ww W x₀ p.1),
    mm (mm d.jX (c1 hn p.2.1) + mm d.j0 (ww W x₀ p.1)) p.2.2 + mm d.jX (c2 hn p.2.1))
def Q0 {d : HypDec B W t} (I : IkD d n) (μ : Measure (Mx D W.rank t)) : Measure (Par D n t W) :=
  I.m.prod (I.μ₁.prod μ)
def rho {d : HypDec B W t} (hn : W.rank + t = n) (I : IkD d n) (μ : Measure (Mx D W.rank t))
    (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E) : Measure (Mx D B.rank W.rank × Mx D B.rank t) :=
  (Q0 I μ).map (zp d hn x₀)
def nuT {d : HypDec B W t} (hn : W.rank + t = n) (I : IkD d n) (μ : Measure (Mx D W.rank t))
    (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E) : Measure (Mx D B.rank W.rank × Mx D B.rank t) :=
  (I.νK.prod (Q0 I μ)).map fun p => ac B ((p.1 : GA D B)⁻¹) (zp d hn x₀ p.2)
end GlobalTheory.CompanionTheory.ColumnSplitting
namespace GlobalTheory.CompanionTheory.ColumnSplitting
variable {D : D7} {n t : ℕ} {B W : HSp D}
end GlobalTheory.CompanionTheory.ColumnSplitting
namespace GlobalTheory.CompanionTheory.ColumnSplitting
variable {D : D7} {n t : ℕ} {B W : HSp D}
def XU (d : HypDec B W t) (hn : W.rank + t = n) (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E) (h : GA D W) (U : Mx D t n) :
    Mx D B.rank n :=
  mm d.jX U + mm d.j0 (jn hn (ww W x₀ h) 0)
end GlobalTheory.CompanionTheory.ColumnSplitting
namespace GlobalTheory.CompanionTheory.ColumnSplitting
def Dom : Prop := ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (a b c : ℕ) (ι : Fin c → Fin b), Function.Injective ι →
  ∀ Φ ∈ schwartzA θ a b, ∃ M ∈ schwartzA θ a c, (∀ y, 0 ≤ (M y).re ∧ (M y).im = 0) ∧
    ∀ x : Mx D a b, ‖Φ x‖ ≤ (M (x.submatrix id ι)).re
def OrbFin : Prop := ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (W : HSp D) (m : Measure (GA D W)), m.IsHaarMeasure →
  ∀ (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E), x₀.det ≠ 0 → ∀ N ∈ schwartzA θ W.rank W.rank,
    ∫⁻ h, ‖N (ww W x₀ h)‖ₑ ∂m < ⊤
def ZpEq : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) (b₀ : HermE D W.rank),
  b₀.1.det ≠ 0 → ∀ x₀, gramQ W x₀ = b₀.1 → ∀ p : Par D n t W,
    ip B (zp d hn x₀ p).1 (zp d hn x₀ p).1 = rat b₀.1 ∧ yv B b₀ (zp d hn x₀ p) = p.2.2 ∧ qv B b₀ (zp d hn x₀ p) = 0
def AcEq : Prop := ∀ (D : D7) (r t : ℕ) (V : HSp D) (b₀ : HermE D r) (g : GA D V) (z : Mx D V.rank r × Mx D V.rank t),
  ip V (ac V g z).1 (ac V g z).1 = ip V z.1 z.1 ∧ yv V b₀ (ac V g z) = yv V b₀ z ∧ qv V b₀ (ac V g z) = qv V b₀ z
def JnPi : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) x₀ (g : GA D B) (p : Par D n t W),
  jn hn (ac B g (zp d hn x₀ p)).1 (ac B g (zp d hn x₀ p)).2 =
    mm (mt B g) (mm (XU d hn x₀ p.1 p.2.1) (bl hn 1 p.2.2 0 1))
def JnBl : Prop := ∀ (D : D7) (n t a : ℕ) (r : ℕ) (hn : r + t = n) (w : Mx D a r) (v : Mx D a t) (y : Mx D r t),
  mm (jn hn w v) (bl hn 1 y 0 1) = jn hn w (mm w y + v)
def Ext0 : Prop := ∀ (D : D7) (n t : ℕ) (W : HSp D) (hn : W.rank + t = n) x₀ (h : GA D W),
  mm (mt W h⁻¹) (rat (ext0 hn x₀)) = jn hn (ww W x₀ h) 0
def Shift : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) (I : IkD d n)
  (Φ : Mx D B.rank n → ℂ) (y : Mx D W.rank t) (a : Mx D W.rank n),
    ikp I (fun X => Φ (mm X (bl hn 1 y 0 1))) a = ikp I Φ (mm a (bl hn 1 y 0 1))
def IkLint : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (I : IkD d n) θ, IsInfFam θ →
  ∀ M ∈ schwartzA θ B.rank n, (∀ x, 0 ≤ (M x).re ∧ (M x).im = 0) → ∀ a : Mx D W.rank n,
    ∫⁻ U, ∫⁻ k : I.l.K, ‖M (mm (mt B ((k : GA D B)⁻¹)) (mm d.jX U + mm d.j0 a))‖ₑ ∂I.νK ∂I.μ₁ = ‖ikp I M a‖ₑ
def Fub4 : Prop := ∀ (α β γ δ : Type) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  (a : Measure α) (b : Measure β) (c : Measure γ) (e : Measure δ) [SFinite a] [SFinite b] [SFinite c] [SFinite e],
  (∀ f : α × β × γ × δ → ℂ, Integrable f (a.prod (b.prod (c.prod e))) →
    ∫ p, f p ∂(a.prod (b.prod (c.prod e))) = ∫ y, ∫ h, ∫ u, ∫ k, f (k, h, u, y) ∂a ∂c ∂b ∂e) ∧
  (∀ f : α × β × γ × δ → ℝ≥0∞, Measurable f →
    ∫⁻ p, f p ∂(a.prod (b.prod (c.prod e))) = ∫⁻ y, ∫⁻ h, ∫⁻ u, ∫⁻ k, f (k, h, u, y) ∂a ∂c ∂b ∂e)
def Law : Prop := ∀ (D : D7) (n t : ℕ) (B W : HSp D) (d : HypDec B W t) (hn : W.rank + t = n) (I : IkD d n)
  (μ : Measure (Mx D W.rank t)), μ.IsAddHaarMeasure → ∀ x₀ (q : GlobalTheory.RegSW.stab d),
    (rho hn I μ x₀).map (ac B (q : GA D B)) = ((GlobalTheory.RegSW.absDet d q)⁻¹ ^ (W.rank + t) : ℝ≥0) • rho hn I μ x₀
def core {D : D7} {n t : ℕ} {B W : HSp D} {d : HypDec B W t} (hn : W.rank + t = n) (I : IkD d n) (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E)
    (Φ : Mx D B.rank n → ℂ) (η : Mx D W.rank t → ℂ) (p : I.l.K × Par D n t W) : ℂ :=
  Φ (mm (mt B ((p.1 : GA D B)⁻¹)) (mm (XU d hn x₀ p.2.1 p.2.2.1) (bl hn 1 p.2.2.2 0 1))) * conj (η p.2.2.2)
end GlobalTheory.CompanionTheory.ColumnSplitting
end


