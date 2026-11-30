-- Prove2me | Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdaptedStandardBasis
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdaptedStandardBasis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:03.663303+00:00
-- url     : https://prove2.me/theorems/b4cf29d0-9244-5534-a875-7225da79ed15
-- title:
--   Adapted Standard Basis
-- statement:
--   Definitions and structural lemmas for Adapted Standard Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/AdaptedStandardBasis.lean

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
section Weights
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
def IsThetaWt (la : Weight Dw) (n : ℕ) : Prop :=
  8 ∣ n ∧ (∀ τ, Antitone (la τ)) ∧
    (∀ τ (i : Fin (Dw.p + Dw.q)), (i : ℕ) < Dw.p → ((n / 2 : ℕ) : ℤ) ≤ la τ i) ∧
    (∀ τ (i : Fin (Dw.p + Dw.q)), Dw.p ≤ (i : ℕ) → la τ i ≤ -((n / 2 : ℕ) : ℤ)) ∧
    ∀ τ (i k : Fin (Dw.p + Dw.q)), (i : ℕ) + 1 = Dw.p → (k : ℕ) = Dw.p → (n : ℤ) + 2 < la τ i - la τ k
abbrev thetaG (la : Weight Dw) (n : ℕ) : WTZ E := wtOf Dw la ((n / 2 : ℕ) : ℤ)
def what₂ (la : Weight Dw) (n : ℕ) : (E →+* ℂ) × ℕ → ℕ := fun x => ((thetaG Dw la n).1 x).toNat
def size (la : Weight Dw) : ℝ := ∑ τ, ∑ i, |(la τ i : ℝ)|
def degree (a : (E →+* ℂ) × ℕ → ℕ) : ℕ := ∑ τ : E →+* ℂ, ∑ i : Fin (Dw.mult τ), a (τ, i)
def width (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : ℕ := n + 2 * Finset.univ.sup fun τ : E →+* ℂ => a (τ, 0)
example (n : ℕ) (h : 8 ∣ n) :
    IsThetaWt Dw (fun _ i => if (i : ℕ) < Dw.p then ((n / 2 : ℕ) : ℤ) + 1 else -((n / 2 : ℕ) : ℤ) - 2) n := by
  refine ⟨h, fun τ i k hik => ?_, fun τ i hi => ?_, fun τ i hi => ?_, fun τ i k hi hk => ?_⟩
  · have : (i : ℕ) ≤ k := hik
    dsimp only
    split_ifs <;> omega
  · simp [hi]
  · simp [not_lt.2 hi]
  · dsimp only
    split_ifs <;> omega
end Weights
section Family
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
def Adapted (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (bad : ℕ) {n : ℕ} (Λ : GenLat E n) : Prop :=
  Λ.Unimod ∧ ∃ I : Ideal (𝓞 E), I ⊔ Ideal.span {(bad : 𝓞 E)} = ⊤ ∧
    (∀ P : Ideal (𝓞 E), P.IsPrime → I ≤ P → P.map (H.bar : 𝓞 E →+* 𝓞 E) ≠ P) ∧
    I • Λ.La ≤ stdLat E n ∧ I • stdLat E n ≤ Λ.La
def rootDisc (K : Type) [Field K] [NumberField K] : ℝ := |(discr K : ℝ)| ^ ((1 : ℝ) / (finrank ℚ K : ℝ))
variable (Xo : Moduli Dw l) (c : Coeff l)
def polyNorm {n : ℕ} (P : MvPolynomial (LtN Dw n) c.F) : ℝ :=
  Real.sqrt (∑ s : c.F →+* ℂ, ∑ m ∈ P.support, ‖s (P.coeff m)‖ ^ 2)
variable (Dw) in

def harmRank (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : ℕ :=
  finrank ℚ c.F * finrank c.F (Submodule.span c.F
    (HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) fun τ i => a (τ, i)))
def IsShortPoly (B : ℝ) (a : (E →+* ℂ) × ℕ → ℕ) {n : ℕ} (Λ : GenLat E n) (P : MvPolynomial (LtN Dw n) c.F) : Prop :=
  P ∈ harmL c Λ a ∧ polyNorm c P ≤
    Real.sqrt (((harmRank Dw c a n : ℝ) + 3) / 4) * Real.sqrt (finrank ℚ c.F) * rootDisc c.F *
      Real.exp (13 * ((Dw.p + Dw.q : ℕ) : ℝ) * B * (degree Dw a : ℝ))
variable (Dw) in

def IsBeta {n : ℕ} (Λ : GenLat E n) (β : c.F) : Prop :=
  β ≠ 0 ∧ BetaIs (Dw := Dw) c Λ β ∧ BetaAbs (Dw := Dw) c Λ β
def IsTheta (nab : NabV Xo c) (G : WTZ E) {n : ℕ} (Λ : GenLat E n) (β : c.F) (N : ℕ) (x₀ : Fin n → Dw.La)
    (P : MvPolynomial (LtN Dw n) c.F) (f : Rul Xo c) : Prop :=
  f ∈ secZ Xo c (exZ Dw G) ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] (y : FrPt Xo c k),
      ShortValAt Xo c nab (x0Dat (l := l) c x₀) Λ β N P y (evR Xo c f y)
def IsMemberData (bad : ℕ) (B : ℝ) (a : (E →+* ℂ) × ℕ → ℕ) {n : ℕ} (Λ : GenLat E n) (N : ℕ) (x₀ : Fin n → Dw.La)
    (P : MvPolynomial (LtN Dw n) c.F) : Prop :=
  Adapted H bad Λ ∧ Λ.LevOK N l.M ∧ AdmX (l := l) false x₀ ∧ IsShortPoly c B a Λ P
def family (nab : NabV Xo c) (bad : ℕ) (B : ℝ) (la : Weight Dw) (n : ℕ) : Set (Rul Xo c) :=
  {f | ∃ (Λ : GenLat E n) (β : c.F) (N : ℕ) (x₀ : Fin n → Dw.La) (P : MvPolynomial (LtN Dw n) c.F),
    IsMemberData c bad B (what₂ Dw la n) Λ N x₀ P ∧ IsBeta Dw c Λ β ∧
      IsTheta Xo c nab (thetaG Dw la n) Λ β N x₀ P f}
def Rational (nab : NabV Xo c) (bad : ℕ) (B : ℝ) (la : Weight Dw) (n : ℕ) : Prop :=
  ∀ (Λ : GenLat E n) (N : ℕ) (x₀ : Fin n → Dw.La) (P : MvPolynomial (LtN Dw n) c.F),
    IsMemberData c bad B (what₂ Dw la n) Λ N x₀ P →
      (∃ β, IsBeta Dw c Λ β) ∧ ∀ β, IsBeta Dw c Λ β → ∃ f, IsTheta Xo c nab (thetaG Dw la n) Λ β N x₀ P f
variable {Xo c} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
def SupLe (x : ℝ) (G : WTZ E) (Z : Comp Xo c) (σ : c.F →+* ℂ) (f : Rul Xo c) (A : ℝ) : Prop :=
  ∀ z ∈ framesOn (U (goodOf c σ)) Z, homN (U (goodOf c σ)) x G f z ≤ Real.exp A
def ShortSpan (x : ℝ) (G : WTZ E) (S : Set (Rul Xo c)) (A A' : ℝ) : Prop :=
  (∀ f ∈ S, f ∈ cuspW Xo c U G) ∧
    (∀ f ∈ S, ∀ (Z : Comp Xo c) (σ : c.F →+* ℂ), SupLe U x G Z σ f A) ∧
    (∃ Na : ℕ, 0 < Na ∧ Real.log Na ≤ A' ∧
      ∀ f ∈ S, ∀ h : f ∈ cuspW Xo c U G, (Na • ⟨f, h⟩ : cuspW Xo c U G) ∈ latW U G) ∧
    ∀ Z : Comp Xo c, Submodule.span c.F ((fun f => GlobalTheory.FlatLine.idem Z * f) '' S) = cuspOn U Z G
end Family
section Constants
variable (D : D7) (large₂ : SizeData₂ D)
def levelM (e : ℕ) : ℕ := D.host.g 0 * D.host.g 1 * 15 ^ e
def badM (M : ℕ) : ℕ := D.host.QS * D.host.q * D.host.d * M
def constB (M n w dg : ℕ) : ℝ :=
  Real.log M + Real.log (Ideal.absNorm D.host.ccK) + Real.log D.host.rdE +
    Real.log ((D.R.f : ℝ) * D.R.r * n * w * ((dg : ℝ) + 2))
def constP (B : ℝ) : ℝ := (D.R.f : ℝ) * D.R.r * (24 * B + Real.log Real.pi / 2)
def constG (K : Type) [Field K] [NumberField K] (B : ℝ) (p : ℕ) : ℝ :=
  constP D B + (3 * large₂.sc.L + 2 * (Real.log (finrank ℚ K) + Real.log (rootDisc K))) +
    2 * (D.R.f : ℝ) * D.R.r * (WeightAlgebra.lamStar D + 2 * Real.log p) + 31 * zBase large₂
def Page : Prop :=
  (∃ P : ParameterChoice' D large₂, Nonempty (ParamsT D large₂ P)) ∧ SizesAt large₂ ∧ 9 ≤ D.R.r ∧ 10 ≤ large₂.sc.L ∧
    Ideal.absNorm D.host.ccK ≤ D.host.d
end Constants
section Statement
variable (D : D7) (large₂ : SizeData₂ D)
def IsHostOf (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) : Prop :=
  H.d = D.host.d ∧ (H.rt : D.host.E) = D.host.sqrtMinusD ∧ H.rt0 = D.host.φ₀ D.host.sqrtMinusD
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
def Objects (j e : ℕ) (Xo : Moduli Dw l) (c : Coeff l) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (nab : NabV Xo c) :
    Prop :=
  IsHostOf D H ∧ IsDatW D j Dw ∧
    (4 ≤ e ∧ l.M = levelM D e ∧ l.A = 1 ∧ Real.log l.M ≤ 30 * large₂.sc.L) ∧
    ((∀ y : D.what₂.O, D.what₂.embLL (D.what₂.OtoLL y) ∈ c.F) ∧ KPsiIn (Dw := Dw) c ∧ FnAlgClosed Xo c) ∧
    (∀ σ, GoodEmb c σ → IsUnf (U σ) ∧ ∀ k (τ : D.host.E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = xiR D) ∧
    ∃ _ : StarRing (𝓞 D.host.E), IsNab Xo c nab
def InRange (Dw : Datum H) (la : Weight Dw) (n : ℕ) : Prop :=
  IsThetaWt Dw la n ∧ 8 * D.R.f * D.R.r + 4 ≤ n ∧ (D.R.f : ℝ) * D.R.r * n ≤ large₂.sc.b ∧ size Dw la ≤ large₂.sc.b ^ 2
def constBAt (l : Level H) (Dw : Datum H) (la : Weight Dw) (n : ℕ) : ℝ :=
  constB D l.M n (width (what₂ Dw la n) n) (degree Dw (what₂ Dw la n))
def Concl (Xo : Moduli Dw l) (c : Coeff l) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (nab : NabV Xo c)
    (la : Weight Dw) (n p : ℕ) : Prop :=
  Rational Xo c nab (badM D l.M) (constBAt D l Dw la n) la n ∧
    ShortSpan U (xiR D) (thetaG Dw la n) (family Xo c nab (badM D l.M) (constBAt D l Dw la n) la n)
      (constG D large₂ c.F (constBAt D l Dw la n) p * (size Dw la + n)) (31 * zBase large₂ * (size Dw la + n))
def GminAt (j : ℕ) : Prop :=
  ∀ (e : ℕ) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l)
    (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (nab : NabV Xo c), Objects D large₂ j e Xo c U nab →
    ∀ (la : Weight Dw) (n : ℕ), InRange D large₂ Dw la n →
      ∀ p : ℕ, p = D.host.pde ∨ p = D.host.pde' → Concl D large₂ Xo c U nab la n p
end Statement
def Gmin : Prop :=
  ∀ (D : D7) (large₂ : SizeData₂ D), Page D large₂ → ∀ j, 1 ≤ j → j < D.R.m → GminAt D large₂ j
def GminWithDefinite : Prop :=
  ∀ (D : D7) (large₂ : SizeData₂ D), Page D large₂ → ∀ j, 1 ≤ j → j ≤ D.R.m → GminAt D large₂ j
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData


