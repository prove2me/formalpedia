-- Prove2me | Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:46:21.740426+00:00
-- url     : https://prove2.me/theorems/bf7e6bea-35e3-5229-81f7-7fac2f7108f8
-- title:
--   True Column Choices Hecke Char Reference Eq One
-- statement:
--   Definitions and structural lemmas for True Column Choices Hecke Char Reference Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TrueColumnChoicesHeckeCharReferenceEqOne.lean

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_60.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_finiteAdele_baseChange_equiv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
section Reads
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def afIso : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E :=
  (GlobalTheory.AdeleBaseChange.exists_finiteAdele_baseChange_equiv F E).choose
def finAf : Ideles E →* (AfE F E)ˣ :=
  Units.map (((afIso F E).symm : FiniteAdeleRing (𝓞 E) E →* AfE F E).comp
    (MonoidHom.snd (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E)))
theorem afIso_finAf (a : Ideles E) : afIso F E (finAf F E a : AfE F E) = (a : AdeleRing (𝓞 E) E).2 :=
  (afIso F E).apply_symm_apply _
variable {F E} {K : Type} [Field K] (σ : K →+* ℂ)
def Reads (μ : Chr F E K) (ξ : HChar E) : Prop :=
  ∀ a : Ideles E, ((ξ.1 a : ℂˣ) : ℂ) = σ ((μ (finAf F E a) : Kˣ) : K)
variable {σ}
theorem Reads.unique {μ : Chr F E K} {ξ ξ' : HChar E} (h : Reads σ μ ξ) (h' : Reads σ μ ξ') : ξ = ξ' :=
  Subtype.ext (MonoidHom.ext fun a => Units.ext ((h a).trans (h' a).symm))
variable (σ) in

theorem reads_one : Reads σ (1 : Chr F E K) (1 : HChar E) := fun a => by
  show ((1 : ℂˣ) : ℂ) = σ ((1 : Kˣ) : K)
  simp
theorem Reads.apply {μ : Chr F E K} {ξ : HChar E} (h : Reads σ μ ξ) (a : Ideles E) (y : (AfE F E)ˣ)
    (hy : afIso F E (y : AfE F E) = (a : AdeleRing (𝓞 E) E).2) : ((ξ.1 a : ℂˣ) : ℂ) = σ ((μ y : Kˣ) : K) := by
  have : y = finAf F E a := Units.ext ((afIso F E).injective (hy.trans (afIso_finAf F E a).symm))
  rw [this]
  exact h a
end Reads
def chiId {L : Type} [Field L] [NumberField L] (χ : HChar L) (𝔞 : Submodule (𝓞 L) L) : ℂ :=
  ((∏ᶠ w : HeightOneSpectrum (𝓞 L), χ.val w ^ (ordSub w 𝔞).toNat : ℂˣ) : ℂ)
theorem chiId_span_singleton {L : Type} [Field L] [NumberField L] (χ : HChar L) (u : Lˣ) :
    chiId χ (Submodule.span (𝓞 L) {(u : L)}) =
      ((∏ᶠ w : HeightOneSpectrum (𝓞 L), χ.val w ^ (ordF w u).toNat : ℂˣ) : ℂ) := by
  simp only [chiId, ordSub_span_singleton]
theorem chiId_one {L : Type} [Field L] [NumberField L] (χ : HChar L) : chiId χ 1 = 1 := by
  have h := chiId_span_singleton χ 1
  rw [Units.val_one, ← Submodule.one_eq_span] at h
  rw [h]
  simp [ordF]
theorem detId_std {R : Ranks} (H : Host R) (N : ℕ) : Th.detId H (Th.stdL H N) (Th.stdL H N) = 1 := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨A, hA, rfl⟩
    have h : ∀ i j, ∃ b : 𝓞 H.E, algebraMap (𝓞 H.E) H.E b = A i j := fun i j => by
      have h1 : (Pi.single j 1 : Fin N → H.E) ∈ Th.stdL H N := fun k _ => by
        by_cases e : k = j
        · subst e
          rw [Pi.single_eq_same]
          exact Submodule.one_le.1 le_rfl
        · rw [Pi.single_eq_of_ne e]
          exact Submodule.zero_mem _
      have h2 := Submodule.mem_one.1 (hA _ h1 i trivial)
      simpa using h2
    choose b hb using h
    have e : A = (algebraMap (𝓞 H.E) H.E).mapMatrix (Matrix.of b) := Matrix.ext fun i j => (hb i j).symm
    rw [e, ← RingHom.map_det]
    exact Submodule.mem_one.2 ⟨_, rfl⟩
  · exact Submodule.one_le.2 (Submodule.subset_span ⟨1, fun v hv => by simpa using hv, Matrix.det_one.symm⟩)
abbrev embT {R : Ranks} (H : Host R) (τ : Tau R) : H.E →+* ℂ := H.emb (τ : R.GG)
structure AmbIn {R : Ranks} (H : Host R) where

  δ : ℂ

  V : Th.VacIn H (embT H) ⊤ δ

  cD : Tau R → ℂ
structure AmbIn.Ok {R : Ranks} {H : Host R} (J : AmbIn H) : Prop where
  delta : Th.IsDiscriminantTwelfthRootOfIdealLattice H ⊤ J.δ
  dgen : Th.IsDgen H (embT H) J.cD
def AmbIn.amb (B : Base) (J : AmbIn B.host) (χ : Submodule (𝓞 B.host.E) B.host.E → ℂ) : Amb B.fields where
  σ₀ := B.embLL
  δ := J.δ
  d := B.host.d
  sc := (TaylorLogMetric.area (Th.lamOf B.host ⊤ J.δ))⁻¹
  AA := Th.perAA B.host ⊤
  cD := J.cD
  e a b N N' := J.V.eNat χ a b N N'
  chiF a b N N' := Th.chiFac B.host χ a b N N'
def duStarOf {R : Ranks} (H : Host R) (hc : Tau R → HCParam R) : ℝ :=
  (letI := H.cmStar; Formalism.HermitianLatticesTheory.mass (StandardLattice.stdForm H.E R.k) (StandardLattice.stdLat H.E R.k)) *
    (StandardLattice.idxColLoc (H.g 0) R.k ^ R.f * StandardLattice.idxColLoc (H.g 1) R.k ^ R.f) *
    ∏ τ, StandardLattice.dimV fun i => (((hc τ).u i : ℚ) : ℝ)
structure ColIn (B : Base) (X : PreX B.toPre) where

  C : HFrame B.host fun j τ => (B.hc τ).e j

  Ch : Chars B.fields (B.primes X) B.R.m

  sel : HeightOneSpectrum (𝓞 B.fields.F) → HeightOneSpectrum (𝓞 B.fields.E)

  S : Set ℕ

  ι : Type
  [finι : Fintype ι]

  tup : ι → Tup B.fields.F B.fields.E B.fields.K S
  tup_inj : Function.Injective tup

  mu0 : ι

  muStar : ι

  muStar' : ι
  trueColumn_tuple_trivial_eq_one : tup mu0 = 1

  xi : ι → HChar B.host.E

  cst : ∀ a, LocCst B.fields (rowSG (B.primes X) sel (tup a))

  idx : ∀ a, ChIdx B.fields (B.primes X) B.R (QE sel (tup a : Chr B.fields.F B.fields.E B.fields.K))

  J : AmbIn B.host
attribute [instance] ColIn.finι
namespace ColIn
variable {B : Base} {X : PreX B.toPre} (I : ColIn B X)
def glob : ChGlob B.fields B.R.m where
  σ₀ := B.embLL
  xi0 := B.host.xi0
  mu0 := I.C.mu0
def chi : Submodule (𝓞 B.host.E) B.host.E → ℂ := chiId I.C.chiPsi
def A : Amb B.fields := I.J.amb B I.chi
abbrev Q (a : I.ι) : Finset (HeightOneSpectrum (𝓞 B.fields.E)) := QE I.sel (I.tup a : Chr B.fields.F B.fields.E B.fields.K)
open Classical in

def SQ : Finset (HeightOneSpectrum (𝓞 B.host.E)) := Finset.univ.biUnion I.Q
abbrev dat : Dat := B.dat X I.Ch
structure Ok : Prop where

  spaces : letI := B.host.cmStar; DiagSpaces B.sp
  ch_ok : I.Ch.Ok

  ch_tied : I.Ch.Tied B.embLL (fun j τ => (B.hc τ).e j) I.C.mu0 I.C.eta

  weil : I.Ch.WeilTied B.embLL B.host.xi0

  pibar : ∀ k w, w ∈ (B.primes X).vG k ↔ I.C.P.Div k w
  sel_ok : IsSel B.fields I.sel

  T_mem : ∀ u, B.T u ∈ I.S

  g_mem : ∀ i, B.host.g i ∈ I.S

  ram_mem : ∀ p : ℕ, p.Prime → p ∣ B.host.condN → p ∈ I.S

  xi_reads : ∀ a, Reads B.embLL (I.tup a : Chr B.fields.F B.fields.E B.fields.K) (I.xi a)

  xi_star : I.xi I.muStar = I.C.del
  xi_star' : I.xi I.muStar' = I.C.del'

  sharp : ∀ a, (I.cst a).sharp = true

  idx_ok : ∀ a, (I.idx a).Ok I.Ch I.sel (I.tup a) (I.cst a) I.glob (B.R.m - 2)
  amb_ok : I.J.Ok

  duStar : ∀ u, (B.duStar u : ℝ) = duStarOf B.host (B.hcW u)
variable {I}
theorem Ok.trueColumnChoices_heckeChar_reference_eq_one (h : I.Ok) : I.xi I.mu0 = 1 := by
  have h1 := h.xi_reads I.mu0
  rw [I.trueColumn_tuple_trivial_eq_one] at h1
  exact h1.unique (reads_one _)
end ColIn
section Record
variable (B : Base) (C : Cols B) (W : RowsRest B C) (V : DivStage B C W) (S : SStage B C W) (N : NStage B C W) (G : GJStage B C)
def seamOf : Seam (assemble B C W V S N G) B.fields where
  iE := RingEquiv.refl _
  iT := Equiv.refl _
  σ₀ := B.embLL
def AmbIn.toRec (J : AmbIn B.host) : Formalism.L2.Ker.Base (assemble B C W V S N G) ⊤ J.δ :=
  Th.VacIn.toRec (D := assemble B C W V S N G) J.V
end Record
example {B : Base} {X : PreX B.toPre} (I : ColIn B X) (h : I.Ok) (v : HeightOneSpectrum (𝓞 B.host.E))
    (hv : Formalism.L2.Host.OverP B.host B.host.pde v) : I.muStar ≠ I.mu0 := by
  intro e
  have h1 : I.C.del = 1 := by rw [← h.xi_star, e, h.trueColumnChoices_heckeChar_reference_eq_one]
  have h2 := (I.C.isDel.ine v hv 1).1 fun x _ => by rw [h1]; simp
  omega
example {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field K] (σ : K →+* ℂ)
    (μ : Chr F E K) (ξ : HChar E) (h : Reads σ μ ξ) (a : Ideles E) (ha : (a : AdeleRing (𝓞 E) E).2 = 1) : ξ.1 a = 1 := by
  apply Units.ext
  rw [h.apply a 1 (by rw [ha, Units.val_one, map_one])]
  simp
example {R : Ranks} (H : Host R) (χ : HChar H.E) (N N' : ℕ) : Th.chiFac H (chiId χ) N N' (Th.stdL H N) (Th.stdL H N') = 1 := by
  simp [Th.chiFac, detId_std, chiId_one]
end GlobalTheory.Mem.Col2
end


