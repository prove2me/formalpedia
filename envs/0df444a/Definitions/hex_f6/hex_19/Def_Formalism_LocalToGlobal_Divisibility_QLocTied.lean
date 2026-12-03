-- Prove2me | Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
-- name    : Formalism_LocalToGlobal_Divisibility_QLocTied
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:09:17.75354+00:00
-- url     : https://prove2.me/theorems/f6197747-1964-5672-93a8-4b6d304d4aab
-- title:
--   QLoc Tied
-- statement:
--   Definitions and structural lemmas for QLoc Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/QLocTied.lean

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Theorems.hex_16.hex_1e.Thm_Formalism_E_FockPermanent_deg1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
namespace Formalism.L2.DIV
namespace QLoc
section Local
variable {F : Type} [Field F]
def chi0 (δ : Fˣ →* ℂˣ) (x : F) : ℂ :=
  open Classical in if h : x = 0 then 0 else ((δ (Units.mk0 x h) : ℂˣ) : ℂ)
def bAA {r d c : ℕ} (x : Matrix (Fin (r + d)) (Fin (r + c)) F) : Matrix (Fin r) (Fin r) F :=
  x.submatrix (Fin.castAdd d) (Fin.castAdd c)
def bAD {r d c : ℕ} (x : Matrix (Fin (r + d)) (Fin (r + c)) F) : Matrix (Fin r) (Fin c) F :=
  x.submatrix (Fin.castAdd d) (Fin.natAdd r)
def bDA {r d c : ℕ} (x : Matrix (Fin (r + d)) (Fin (r + c)) F) : Matrix (Fin d) (Fin r) F :=
  x.submatrix (Fin.natAdd r) (Fin.castAdd c)
def bDD {r d c : ℕ} (x : Matrix (Fin (r + d)) (Fin (r + c)) F) : Matrix (Fin d) (Fin c) F :=
  x.submatrix (Fin.natAdd r) (Fin.natAdd r)
variable (O : Subring F) (ϖ : F) (nrm : AbsoluteValue F ℝ)
def parJ (r c : ℕ) : Set (GL (Fin (r + c)) F) :=
  {k | k ∈ GLint O (r + c) ∧ bDA (k : Matrix (Fin (r + c)) (Fin (r + c)) F) ∈ IIset O ϖ}
def lamJ (δ : Fˣ →* ℂˣ) {r c : ℕ} (k : GL (Fin (r + c)) F) : ℂ :=
  chi0 δ (bDD (k : Matrix (Fin (r + c)) (Fin (r + c)) F)).det
def phiQ (δ : Fˣ →* ℂˣ) (r d c : ℕ) (x : Matrix (Fin (r + d)) (Fin (r + c)) F) : ℂ :=
  open Classical in
  if bAA x ∈ Jset (GLint O r) ∧ bDA x ∈ IIset O ϖ ∧ bAD x ∈ intMat O r c ∧ bDD x ∈ intMat O d c then
    (chi0 δ (bAA x).det)⁻¹ else 0
def IsSphFn {c : ℕ} (χ : Fin c → F → ℂ) (φ : GL (Fin c) F → ℂ) : Prop :=
  ∀ b : GL (Fin c) F, (b : Matrix (Fin c) (Fin c) F).BlockTriangular id → ∀ k ∈ GLint O c,
    φ (b * k) = ∏ i : Fin c, χ i ((b : Matrix (Fin c) (Fin c) F) i i) *
      ((nrm ((b : Matrix (Fin c) (Fin c) F) i i) ^ (((c : ℝ) - 1) / 2 - (i : ℕ)) : ℝ) : ℂ)
def satC (ν : ℕ → Fˣ →* ℂˣ) (t c : ℕ) (a : Fin c) (x : F) : ℂ :=
  chi0 (ν ((a : ℕ) / t + 1)) x * ((nrm x ^ ((((a : ℕ) % t : ℕ) : ℝ) - ((t : ℝ) - 1) / 2) : ℝ) : ℂ)
variable [TopologicalSpace F] [IsTopologicalRing F]
structure IsUnrM (r c : ℕ) (χ : Fin c → F → ℂ) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)) : Prop where
  smooth : ∀ x : V, IsOpen {m | ρ m x = x}
  irred : ∀ W : Submodule ℂ V, (∀ m, ∀ x ∈ W, ρ m x ∈ W) → W = ⊥ ∨ W = ⊤
  sph : ∃ v₀ : V, ‖v₀‖ = 1 ∧ (∀ k₁ ∈ GLint O r, ∀ k₂ ∈ GLint O c, ρ (k₁, k₂) v₀ = v₀) ∧
    ∃ (φ : GL (Fin c) F → ℂ) (κ : Measure (GL (Fin c) F)), IsSphFn O nrm χ φ ∧ κ.IsMulLeftInvariant ∧
      κ (GLint O c : Set (GL (Fin c) F)) = 1 ∧
      ∀ g : GL (Fin c) F, inner ℂ v₀ (ρ (1, g) v₀) = ∫ k in (GLint O c : Set (GL (Fin c) F)), φ (k * g) ∂κ
def typeSp (δ : Fˣ →* ℂˣ) (r c : ℕ) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)) : Submodule ℂ (GL (Fin (r + c)) F → V) where
  carrier := {f | (∀ (p : GL (Fin (r + c)) F) (m₁ : GL (Fin r) F) (m₂ : GL (Fin c) F),
      bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 →
      bAA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = (m₁ : Matrix (Fin r) (Fin r) F) →
      bDD (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = (m₂ : Matrix (Fin c) (Fin c) F) → ∀ g,
      f (p * g) = (((nrm (m₁ : Matrix (Fin r) (Fin r) F).det ^ ((c : ℝ) / 2) *
          nrm (m₂ : Matrix (Fin c) (Fin c) F).det ^ (-(r : ℝ) / 2) : ℝ) : ℂ) *
        ((δ (Matrix.GeneralLinearGroup.det m₂) : ℂˣ) : ℂ)) • ρ (m₁, m₂) (f g)) ∧
    ∀ k ∈ parJ O ϖ r c, ∀ g, f (g * k) = lamJ δ k • f g}
  zero_mem' := ⟨fun _ _ _ _ _ _ _ => by simp, fun _ _ _ => by simp⟩
  add_mem' := by
    rintro f f' ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun p m₁ m₂ a b c g => ?_, fun k hk g => ?_⟩
    · simp only [Pi.add_apply, h1 p m₁ m₂ a b c g, h3 p m₁ m₂ a b c g, map_add, smul_add]
    · simp only [Pi.add_apply, h2 k hk g, h4 k hk g, smul_add]
  smul_mem' := by
    rintro z f ⟨h1, h2⟩
    refine ⟨fun p m₁ m₂ a b c g => ?_, fun k hk g => ?_⟩
    · simp only [Pi.smul_apply, h1 p m₁ m₂ a b c g, map_smul]
      exact smul_comm _ _ _
    · simp only [Pi.smul_apply, h2 k hk g]
      exact smul_comm _ _ _
def mcoef {n : ℕ} (μ : Measure (GL (Fin n) F)) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : GL (Fin n) F → V) (g : GL (Fin n) F) : ℂ :=
  ∫ k in (GLint O n : Set (GL (Fin n) F)), inner ℂ (f k) (f (k * g)) ∂μ
def IsTypeDim (δ : Fˣ →* ℂˣ) (ν : ℕ → Fˣ →* ℂˣ) (r t j n : ℕ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (ρ : GL (Fin r) F × GL (Fin (j * t)) F →* (V ≃ₗᵢ[ℂ] V)),
    IsUnrM O nrm r (j * t) (satC nrm ν t (j * t)) ρ ∧ n = Module.finrank ℂ (typeSp O ϖ nrm δ r (j * t) ρ)
def IsStep [MeasurableSpace F] (δ : Fˣ →* ℂˣ) (ν : ℕ → Fˣ →* ℂˣ) (r t j : ℕ) (z : ℂ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (ρ : GL (Fin r) F × GL (Fin (j * t)) F →* (V ≃ₗᵢ[ℂ] V)),
    IsUnrM O nrm r (j * t) (satC nrm ν t (j * t)) ρ ∧ ∃ f ∈ typeSp O ϖ nrm δ r (j * t) ρ,
    ∃ (μ : Measure (GL (Fin (r + j * t)) F)) (dx : Measure (Matrix (Fin (r + (j + 1) * t)) (Fin (r + j * t)) F)),
      μ.IsMulLeftInvariant ∧ μ (parJ O ϖ r (j * t)) = 1 ∧ mcoef O μ f 1 = 1 ∧
      dx.IsAddLeftInvariant ∧ dx (intMat O (r + (j + 1) * t) (r + j * t)) = 1 ∧
      z = localZ μ dx (ν (j + 1) * δ) nrm (phiQ O ϖ δ r ((j + 1) * t) (j * t)) (phiQ O ϖ δ r ((j + 1) * t) (j * t))
        (mcoef O μ f)
end Local
def zVal (q : ℝ) (r t j : ℕ) (x : ℕ → ℂ) : ℂ :=
  ((q ^ (-((j * t * r : ℕ) : ℤ)) * MainNotions.ZetaProductPairs.qE q 1 r * MainNotions.ZetaProductPairs.qE q (t + 1) (j * t) : ℝ) : ℂ) *
    ∏ i ∈ Finset.Ico 1 j, MainNotions.ZetaProductPairs.Lpair q t (x i / x j)
def zVal1 (q : ℝ) (r t : ℕ) : ℝ := MainNotions.ZetaProductPairs.qE q 1 r * q ^ (-((t * r : ℕ) : ℤ))
section AtP
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
def OP : Subring (P.adicCompletion L) := (P.adicCompletionIntegers L).toSubring
def piP : (P.adicCompletion L)ˣ := atFin P (unif P)
def qP : ℕ := Ideal.absNorm P.asIdeal
def Deg1 : Prop := (qP P).Prime ∧ Valued.v ((qP P : ℕ) : P.adicCompletion L) = WithZero.exp (-1 : ℤ)
def IsNrm (nrm : AbsoluteValue (P.adicCompletion L) ℝ) : Prop :=
  ∀ x : (P.adicCompletion L)ˣ, (IsUnitAt P x → nrm x = 1) ∧ (IsUnifAt P x → nrm x = (qP P : ℝ)⁻¹)
def TypeDimAt (δ : (P.adicCompletion L)ˣ →* ℂˣ) (ν : ℕ → (P.adicCompletion L)ˣ →* ℂˣ) (r t j n : ℕ) : Prop :=
  ∃ nrm, IsNrm P nrm ∧ IsTypeDim (OP P) (piP P : P.adicCompletion L) nrm δ ν r t j n
def StepAt (δ : (P.adicCompletion L)ˣ →* ℂˣ) (ν : ℕ → (P.adicCompletion L)ˣ →* ℂˣ) (r t j : ℕ) (z : ℂ) : Prop :=
  ∃ nrm, IsNrm P nrm ∧
    letI : MeasurableSpace (P.adicCompletion L) := borel _
    IsStep (OP P) (piP P : P.adicCompletion L) nrm δ ν r t j z
structure IsDel (δ : (P.adicCompletion L)ˣ →* ℂˣ) : Prop where
  unitary : ∀ x, ‖((δ x : ℂˣ) : ℂ)‖ = 1
  tame : ∀ x, IsUnitAt P x → Valued.v ((x : P.adicCompletion L) - 1) ≤ WithZero.exp (-1 : ℤ) → δ x = 1
  ram : ¬ ∀ x, IsUnitAt P x → δ x = 1
structure IsNu (ν : (P.adicCompletion L)ˣ →* ℂˣ) : Prop where
  unitary : ∀ x, ‖((ν x : ℂˣ) : ℂ)‖ = 1
  unr : ∀ x, IsUnitAt P x → ν x = 1
end AtP
end QLoc
open QLoc
def ThmQ : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)), Deg1 P →
    ∀ (δ : (P.adicCompletion L)ˣ →* ℂˣ) (ν : ℕ → (P.adicCompletion L)ˣ →* ℂˣ), IsDel P δ → (∀ i, IsNu P (ν i)) →
    ∀ r t j : ℕ, 1 ≤ t →
      (∀ n, TypeDimAt P δ ν r t j n → n = 1) ∧
      ∀ z, StepAt P δ ν r t j z → z = zVal (qP P) r t (j + 1) (fun i => ((ν i (piP P) : ℂˣ) : ℂ))
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
def delQ (Tp : TupTied D C nch) (μ : D.what₂.Tup) (P : HeightOneSpectrum (𝓞 D.host.E)) :
    (P.adicCompletion D.host.E)ˣ →* ℂˣ := ((Tp.xi μ)⁻¹).loc P
def nuP (C : CharFrame D) (P : HeightOneSpectrum (𝓞 D.host.E)) (i : ℕ) : (P.adicCompletion D.host.E)ˣ →* ℂˣ :=
  if h : 1 ≤ i ∧ i ≤ D.R.m then ((C.mu0 ⟨i - 1, by omega⟩)⁻¹).loc P else 1
structure QLocTied (Tp : TupTied D C nch) (Z : DivX D)
    (PQ : ∀ μ, Z.QPl μ → HeightOneSpectrum (𝓞 D.host.E)) : Prop where

  qv_eq : ∀ μ v, Z.qv μ v = qP (PQ μ v)

  deg1 : ∀ μ v, Deg1 (PQ μ v)

  ram : ∀ μ v, ¬ (Tp.xi μ).UnrAt (PQ μ v)

  off_g : ∀ μ v k, ¬ OverP D.host (D.host.g k) (PQ μ v)

  nu_eq : ∀ μ v (i : Fin D.R.m), Z.nu μ v (i.1 + 1) = ((((C.mu0 i).val (PQ μ v))⁻¹ : ℂˣ) : ℂ)

  typeDim_eq : ∀ μ v j, j ≤ D.R.m →
    TypeDimAt (PQ μ v) (delQ Tp μ (PQ μ v)) (nuP C (PQ μ v)) D.R.r D.R.t j (Z.typeDim μ v j)

  ZQ_eq : ∀ μ v j, j < D.R.m →
    StepAt (PQ μ v) (delQ Tp μ (PQ μ v)) (nuP C (PQ μ v)) D.R.r D.R.t j (Z.ZQ μ v (j + 1))

  quotientLocalValueFirst_eq : ∀ μ v j, 1 ≤ j → j ≤ D.R.m →
    StepAt (PQ μ v) (delQ Tp μ (PQ μ v)) (fun _ => nuP C (PQ μ v) j) D.R.r D.R.t 0 (Z.quotientLocalValueFirst μ v)
def QLocTiedC {Tp : TupTied D C nch} {Z : DivX D} (T : DivisorCharacterCompatibility D C nch Tp Z)
    (Pv : HeightOneSpectrum (𝓞 D.host.F) → HeightOneSpectrum (𝓞 D.host.E)) : Prop :=
  (∀ μ v, Pv (T.eQPl μ v).1 ∈ aboveF (L := D.host.E) D.host.F (T.eQPl μ v).1) ∧
    QLocTied Tp Z fun μ v => Pv (T.eQPl μ v).1
def PlacesOverPrimesOfHecke (B : PlacesOverCommonPrime D.host) (Pv : HeightOneSpectrum (𝓞 D.host.F) → HeightOneSpectrum (𝓞 D.host.E)) : Prop :=
  (∀ v hv, Pv v = B.P v hv) ∧ ∀ v hv, Pv v = B.P' v hv
def QLocJoint (Tp : TupTied D C nch) (Z : DivX D) : Prop :=
  ∃ (T : DivisorCharacterCompatibility D C nch Tp Z) (Pv : HeightOneSpectrum (𝓞 D.host.F) → HeightOneSpectrum (𝓞 D.host.E)), QLocTiedC T Pv
def QLocJointD (B : PlacesOverCommonPrime D.host) (Tp : TupTied D C nch) (Z : DivX D) : Prop :=
  ∃ (T : DivisorCharacterCompatibility D C nch Tp Z) (Pv : HeightOneSpectrum (𝓞 D.host.F) → HeightOneSpectrum (𝓞 D.host.E)),
    QLocTiedC T Pv ∧ PlacesOverPrimesOfHecke B Pv
structure QLocVal (Z : DivX D) : Prop where
  typeDim : ∀ μ v j, j ≤ D.R.m → Z.typeDim μ v j = 1
  ZQ : ∀ μ v j, 1 ≤ j → j ≤ D.R.m → Z.ZQ μ v j = zVal (Z.qv μ v) D.R.r D.R.t j (Z.nu μ v)
  quotientLocalValueFirst : ∀ μ v, Z.quotientLocalValueFirst μ v = (zVal1 (Z.qv μ v) D.R.r D.R.t : ℂ)
end Formalism.L2.DIV


