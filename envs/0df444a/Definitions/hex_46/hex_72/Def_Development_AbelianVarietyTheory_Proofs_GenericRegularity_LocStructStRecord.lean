-- Prove2me | Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:17:47.229478+00:00
-- url     : https://prove2.me/theorems/4672547a-9bed-5101-a994-3f11d6390f56
-- title:
--   Loc Struct St Record
-- statement:
--   Definitions and structural lemmas for Loc Struct St Record, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LocStructStRecord.lean

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1b.hex_d5.Thm_Formalism_L2_Pj_SecPt_lift_Jid
import Theorems.hex_00.hex_08.Thm_Formalism_L2_Pj_SecPt_lift_alg
import Theorems.hex_d7.hex_82.Thm_Formalism_L2_Pj_mem_RGL_of_stable
import Theorems.hex_ee.hex_12.Thm_Formalism_L2_Pj_nval_nonneg_iff
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_93.hex_14.Thm_Formalism_L2_Pj_toE_eq_top
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero
import Theorems.hex_b3.hex_53.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseKp_algebraMap
import Theorems.hex_e3.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_algebraMap
import Theorems.hex_eb.hex_47.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_algebraMap
import Theorems.hex_f9.hex_6b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_nonneg
import Theorems.hex_98.hex_60.Thm_P2M_Formalism_L2_Pj_evW___a22b3c58d1a9
import Theorems.hex_c9.hex_95.Thm_P2M_Formalism_L2_Pj_hdW___3d04eb31be56
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
namespace GlobalTheory.Reg.UnitBall
def castHom {ι : Type} {Ω : ι → Type} [∀ Z, Field (Ω Z)] {U : Type} [Field U] {Z Z' : ι} (h : Z = Z')
    (f : Ω Z →+* U) : Ω Z' →+* U := h ▸ f
theorem ord_cases {T : CDVR} {o : WithTop ℤ} {u : T.Fr} (h : toE o = nval T.V 1 u) :
    (u = 0 ∧ o = ⊤) ∨ ∃ n : ℤ, valV T.V u = WithZero.exp (-n) ∧ o = (n : WithTop ℤ) := by
  by_cases hu : u = 0
  · subst hu
    rw [nval_zero] at h
    exact Or.inl ⟨rfl, toE_eq_top h⟩
  · right
    rw [nval_of_ne hu] at h
    refine ⟨vV T.V u, ?_, ?_⟩
    · rw [vV, neg_neg, WithZero.exp_log (valV_ne_zero hu)]
    · cases o with
      | top => exact absurd h.symm (EReal.coe_ne_top _)
      | coe n =>
        have h' : ((n : ℝ) : EReal) = _ := h
        rw [EReal.coe_eq_coe_iff, Nat.cast_one, div_one] at h'
        have : n = vV T.V u := by exact_mod_cast h'
        rw [this]
theorem nval_nonneg_iff {T : CDVR} {u : T.Fr} : 0 ≤ nval T.V 1 u ↔ valV T.V u ≤ 1 := by
  by_cases hu : u = 0
  · subst hu; rw [nval_zero, map_zero]; exact ⟨fun _ => zero_le, fun _ => le_top⟩
  · rw [nval_of_ne hu, EReal.coe_nonneg, Nat.cast_one, div_one, ← WithZero.exp_log (valV_ne_zero (V := T.V) hu),
      ← WithZero.exp_zero, WithZero.exp_le_exp, vV]
    constructor
    · intro h
      have : (0 : ℤ) ≤ -WithZero.log (valV T.V u) := by exact_mod_cast h
      omega
    · intro h
      exact_mod_cast (show (0 : ℤ) ≤ -WithZero.log (valV T.V u) by omega)
section Rec
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
def phiPt {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀) : OsK (xplus X E hM) la G.w →+* h.T.Fr :=
  Ideal.Quotient.lift (Jid (xplus X E hM) la G.w) (h.lift.comp (Frac0 (xplus X E hM) la G.w).val.toRingHom) (fun _ hr => h.lift_Jid hr)
theorem phiPt_to {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀) (x : ↥(Frac0 (xplus X E hM) la G.w)) :
    phiPt h (toOsK (xplus X E hM) la G.w x) = h.lift (x : Lw (xplus X E hM) la G.w) := rfl
theorem ord_phiPt {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀) (a : OsK (xplus X E hM) la G.w) :
    toE (ord (unifO (xplus X E hM) la G.N) ζ a) = nval h.T.V 1 (phiPt h a) := by
  obtain ⟨x, rfl⟩ := toOsK_surjective (xplus X E hM) la G.w a
  exact h.ord x
theorem phiPt_Kp {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀) (c : Kp (xplus X E hM) la G.N) :
    phiPt h (algebraMap (Kp (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w) c) = h.ev (algebraMap (Kp (xplus X E hM) la G.N) (Rp (xplus X E hM) la G.N) c) := by
  rw [← (toOsK (xplus X E hM) la G.w).commutes c, phiPt_to, ← h.lift_alg, ← IsScalarTower.algebraMap_apply]
  rfl
theorem phiPt_int (hU : IsUnif (OsK (xplus X E hM) la G.w) (unifO (xplus X E hM) la G.N)) {ζ : PtsG G la} [IsDVRAt ζ] {y₀ : E.Pt' la}
    (h : SecPt ζ y₀) {a : OsK (xplus X E hM) la G.w} (ha : a ∈ As (Op (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w)) :
    valV h.T.V (phiPt h a) ≤ 1 := by
  have h0 := ord_nonneg ζ hU ha
  rcases ord_cases (ord_phiPt h a) with ⟨h1, -⟩ | ⟨n, h1, h2⟩
  · rw [h1, map_zero]; exact zero_le
  · rw [h2] at h0
    have : (0 : ℤ) ≤ n := by exact_mod_cast h0
    rw [h1, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
variable {y : PtsG G la → E.Pt' la} (hs : ∀ ζ, SecPt ζ (y ζ))
theorem op_mem_RGL (hU : IsUnif (OsK (xplus X E hM) la G.w) (unifO (xplus X E hM) la G.N)) [∀ ζ : PtsG G la, IsDVRAt ζ] (o : Op (xplus X E hM) la G.N) :
    ιW hs (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) (algebraMap (Kp (xplus X E hM) la G.N) (Rp (xplus X E hM) la G.N)
      (algebraMap (Op (xplus X E hM) la G.N) (Kp (xplus X E hM) la G.N) o))) ∈ RGL hs := by
  refine mem_RGL_of_stable hs (S := Set.range fun o : Op (xplus X E hM) la G.N =>
    ιW hs (algebraMap (Rp (xplus X E hM) la G.N) (Lw (xplus X E hM) la G.w) (algebraMap (Kp (xplus X E hM) la G.N) (Rp (xplus X E hM) la G.N)
      (algebraMap (Op (xplus X E hM) la G.N) (Kp (xplus X E hM) la G.N) o)))) ?_ ?_ ⟨o, rfl⟩
  · rintro β _ ⟨o, rfl⟩
    refine ⟨hasseOp (xplus X E hM) la G.N β o, ?_⟩
    show _ = hdL hs β (ιW hs _)
    rw [hdW_ι]
    refine congrArg (ιW hs) ?_
    refine Eq.trans ?_ (hasse_algebraMap (xplus X E hM) la G.w β _).symm
    rw [hasseRp_algebraMap, hasseKp_algebraMap]
    rfl
  · rintro _ ⟨o, rfl⟩ ζ
    show 0 ≤ nval _ 1 (evL hs ζ (ιW hs _))
    rw [evW_ι, (hs ζ).lift_alg, ← phiPt_Kp, nval_nonneg_iff]
    exact phiPt_int hU (hs ζ) ((As (Op (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w)).algebraMap_mem o)
def liftable (hU : IsUnif (OsK (xplus X E hM) la G.w) (unifO (xplus X E hM) la G.N)) [∀ ζ : PtsG G la, IsDVRAt ζ] :
    Subalgebra (Op (xplus X E hM) la G.N) (OsK (xplus X E hM) la G.w) where
  carrier := {a | ∃ f d : ↥(Frac0 (xplus X E hM) la G.w), (∀ ζ, (hs ζ).lift (d : Lw (xplus X E hM) la G.w) ≠ 0) ∧
    toOsK (xplus X E hM) la G.w f = toOsK (xplus X E hM) la G.w d * a ∧ ∃ r ∈ RGL hs, ιW hs (f : Lw (xplus X E hM) la G.w) = r * ιW hs (d : Lw (xplus X E hM) la G.w)}
  mul_mem' := by
    rintro a b ⟨f, d, hd, he, r, hr, hf⟩ ⟨f', d', hd', he', r', hr', hf'⟩
    refine ⟨f * f', d * d', fun ζ => ?_, ?_, r * r', (RGL hs).mul_mem hr hr', ?_⟩
    · rw [Subalgebra.coe_mul, map_mul]; exact mul_ne_zero (hd ζ) (hd' ζ)
    · rw [map_mul, map_mul, he, he']; ring
    · rw [Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, map_mul, hf, hf']; ring
  add_mem' := by
    rintro a b ⟨f, d, hd, he, r, hr, hf⟩ ⟨f', d', hd', he', r', hr', hf'⟩
    refine ⟨f * d' + d * f', d * d', fun ζ => ?_, ?_, r + r', (RGL hs).add_mem hr hr', ?_⟩
    · rw [Subalgebra.coe_mul, map_mul]; exact mul_ne_zero (hd ζ) (hd' ζ)
    · rw [map_add, map_mul, map_mul, map_mul, he, he']; ring
    · rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, map_add, map_mul, map_mul,
        map_mul, hf, hf']; ring
  algebraMap_mem' o := by
    refine ⟨algebraMap (Kp (xplus X E hM) la G.N) _ (algebraMap (Op (xplus X E hM) la G.N) (Kp (xplus X E hM) la G.N) o), 1, fun ζ => ?_, ?_, _,
      op_mem_RGL hs hU o, ?_⟩
    · rw [Subalgebra.coe_one, map_one]; exact one_ne_zero
    · rw [map_one, one_mul, AlgHom.commutes]; rfl
    · rw [Subalgebra.coe_one, map_one, mul_one, ← IsScalarTower.algebraMap_apply (Kp (xplus X E hM) la G.N) (Rp (xplus X E hM) la G.N)]
      rfl
section Point
variable {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀)
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω) (jz : Ω →+* h.T.Fr)
  (h2 : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), gF (X.inc u F) = 0 → h.ev (emb (xplus X E hM) la G.N (X.inc u F)) = 0)
  (h3 : ∀ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u), jz (gF (X.inc u F)) * h.ev (emb (xplus X E hM) la G.N (X.inc u F')) =
    jz (gF (X.inc u F')) * h.ev (emb (xplus X E hM) la G.N (X.inc u F)))
include h2 h3
end Point
end Rec
end GlobalTheory.Reg.UnitBall
namespace GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
end GlobalTheory.Reg


