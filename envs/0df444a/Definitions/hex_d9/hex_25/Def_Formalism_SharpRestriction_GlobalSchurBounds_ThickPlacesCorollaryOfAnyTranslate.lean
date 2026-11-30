-- Prove2me | Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:36:33.130135+00:00
-- url     : https://prove2.me/theorems/d9259eb4-6ac3-4311-9eb0-2eb825bd2786
-- title:
--   Thick Places Corollary Of Any Translate
-- statement:
--   Definitions and structural lemmas for Thick Places Corollary Of Any Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ThickPlacesCorollaryOfAnyTranslate.lean

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
def RowLevCard : Prop :=
  ∀ g k m : ℕ, g.Prime → 2 ≤ m → Even m →
    Nat.card {A : GL (Fin (k + m - 1)) (ZMod g) // IsRowLev k (m / 2 - 1) (A : Matrix (Fin (k + m - 1)) (Fin (k + m - 1)) (ZMod g))} =
      g ^ (((k + m - 1) ^ 2 - (k + 1) ^ 2 - 2 * (m / 2 - 1)) / 2) * g ^ (k * (k - 1) / 2)
def IsFreePosition (k rS n : ℕ) (p : Fin n × Fin n) : Prop :=
  Formalism.HermitianLattices.CumulantEstimateDefs.CumulantEstimates.bb k rS p.1.val < Formalism.HermitianLattices.CumulantEstimateDefs.CumulantEstimates.bb k rS p.2.val ∨
    (rS ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val < rS + k)
instance (k rS n : ℕ) : DecidablePred (IsFreePosition k rS n) := fun _ => by unfold IsFreePosition; infer_instance
section P3
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
theorem rank_dimension_identity (R : Ranks) : 2 * R.rS + R.k + 1 = R.k - 1 + R.m := by
  show 2 * (R.m / 2 - 1) + R.k + 1 = R.k - 1 + R.m
  have h1 := R.two_le_m
  have h2 := R.m_add_three_le_k
  obtain ⟨j, hj⟩ := R.m_even
  omega
end P3
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
def DefiniteVolumeEqMass (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ W : HSpace D.host.E, W.SigOK → (∀ τ, W.sig τ = (W.rank, 0)) → D.vol W = massI D W.rank
section Landherr
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def OrthoFam (W : HSpace E) (n : ℕ) : Prop :=
  ∃ e : Fin n → W.V, ∀ i j, W.hT (e i) (e j) = if i = j then 1 else 0
end Landherr
def LandherrSmall (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ W : HSpace D.host.E, W.SigOK → (∀ τ, W.sig τ = (W.rank, 0)) → W.rank ≤ 2 → OrthoFam W W.rank
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
section Transport
open Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence
variable {K V V' : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']
def tMap (e : V ≃ₗ[K] V') (M : Submodule (𝓞 K) V) : Submodule (𝓞 K) V' :=
  M.map ((e : V →ₗ[K] V').restrictScalars (𝓞 K))
theorem mem_tMap (e : V ≃ₗ[K] V') (M : Submodule (𝓞 K) V) (y : V') : y ∈ tMap e M ↔ e.symm y ∈ M := by
  unfold tMap
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨e.symm y, hy, by simp⟩
theorem tMap_symm (e : V ≃ₗ[K] V') (M : Submodule (𝓞 K) V) : tMap e.symm (tMap e M) = M := by
  ext y
  rw [mem_tMap, mem_tMap]
  simp
def cj (e : V ≃ₗ[K] V') (g : V ≃ₗ[K] V) : V' ≃ₗ[K] V' := (e.symm.trans g).trans e
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
theorem tMap_inj (e : V ≃ₗ[K] V') : Function.Injective (tMap (K := K) e) := by
  intro M N hMN
  calc M = tMap e.symm (tMap e M) := (tMap_symm e M).symm
    _ = tMap e.symm (tMap e N) := by rw [hMN]
    _ = N := tMap_symm e N
end Transport
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
structure ColCount (D : D7) (u : D.what₂.Word) where

  ι : Type
  [fι : Fintype ι]

  Γ : ι → Type
  [grp : ∀ i, Group (Γ i)]
  [fin : ∀ i, Fintype (Γ i)]

  Y : Type
  [fY : Fintype Y]
  [act : ∀ i, MulAction (Γ i) Y]

  mass_eq : massI D D.R.k = ∑ i, ((Fintype.card (Γ i) : ℝ))⁻¹

  card_Y : (Fintype.card Y : ℝ) =
    idxPi D (D.host.g 0) (D.host.g 1) * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f

  cls_eq : (D.mem u).C.cls 0 ≃ Σ i, MulAction.orbitRel.Quotient (Γ i) Y

  stab_eq : ∀ i (y : Y), MulAction.stabilizer (Γ i) y ≃*
    (D.mem u).C.stab 0 (cls_eq.symm ⟨i, Quotient.mk'' y⟩)
attribute [instance] ColCount.fι ColCount.grp ColCount.fin ColCount.fY ColCount.act
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
theorem degree_pos_alt (D : D7) : 0 < D.R.f := by
  show 0 < 2 * D.R.ord
  have h1 := D.R.m_le_f
  have h2 := D.R.two_le_m
  omega
def tauOf (D : D7) (n : ℕ) : D.what₂.Tau :=
  (Fintype.equivFinOfCardEq D.what₂.card_Tau).symm ⟨n % D.R.f, Nat.mod_lt _ (degree_pos_alt D)⟩
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
def ratioH (D : D7) (M : ℕ) : ℝ :=
  letI := D.host.cmStar
  ((((M - 1).factorial : ℕ) : ℝ) * (D.host.v / Real.pi) ^ M) ^ D.R.f / Real.sqrt ((2 * D.host.v) ^ D.R.f) *
    Formalism.HermitianLatticesTheory.lValEta D.host.E M
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
section T3
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
def cGr (p q : ℕ) : ℝ := facProd (p + q) / (Real.pi ^ (p * q) * (facProd p * facProd q))
def TheoremThreeHypotheses (C3 : ℝ) {N : ℕ} (ε : Fin N → Bool) (lam : Fin N → ℝ) (ep0 h0 : ℝ) : Prop :=
  Formalism.QuantumDeterminants.IsHCParam lam ∧ Formalism.QuantumDeterminants.GapAtLeast ε lam h0 ∧ Real.exp (-(N : ℝ)) ≤ ep0 ∧ ep0 < 1 / 2 ∧
  C3 * min (nPlus ε : ℝ) (nMinus ε : ℝ) * ((nPlus ε : ℝ) * (nMinus ε : ℝ)) ^ 3 * N * Real.log N / ep0 ^ 2 ≤ h0
def FormalDegreeLowerBound (D : D7) (C3 : ℝ) : Prop :=
  ∀ (N : ℕ) (ε : Fin N → Bool) (lam : Fin N → ℝ) (ep0 h0 : ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (w : H),
    TheoremThreeHypotheses C3 ε lam ep0 h0 → IsDS ε lam σ → w ≠ 0 →
    ∃ Z : ℝ, 0 < Z ∧ Z ≤ (1 - ep0)⁻¹ ∧
      1 / fdegOf ((D.s.cdScale N ε : ENNReal) • Formalism.REAL.muG ε) σ w ≤
        cGr (nPlus ε) (nMinus ε) / (Module.finrank ℂ (lowKSub ε lam σ) : ℝ) *
          (∏ a, ∏ b ∈ univ.filter (fun b : Fin N => a < b ∧ ε a ≠ ε b),
            Real.pi / (lam a - lam b + ((b.val : ℝ) - a.val))) * Z
def FormalDegreeUpperBound (D : D7) (C3 c0 : ℝ) : Prop :=
  ∀ (N : ℕ) (ε : Fin N → Bool) (lam : Fin N → ℝ) (ep0 h0 : ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (w : H),
    TheoremThreeHypotheses C3 ε lam ep0 h0 → IsDS ε lam σ → w ≠ 0 →
    cGr (nPlus ε) (nMinus ε) * (Real.pi ^ (nPlus ε * nMinus ε) *
        (c0 / (2 * N * lamAbs lam)) ^ (nPlus ε * nMinus ε) / ((nPlus ε * nMinus ε).factorial : ℝ)) *
        ((Module.finrank ℂ (lowKSub ε lam σ) : ℝ) / 4) ≤
      (Module.finrank ℂ (lowKSub ε lam σ) : ℝ) ^ 2 /
        fdegOf ((D.s.cdScale N ε : ENNReal) • Formalism.REAL.muG ε) σ w
end T3
def VolumeRatio₂ (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ (W : HSpace D.host.E) (P Q : ℕ), W.SigOK → (∀ τ, W.sig τ = (P, Q)) → 3 ≤ W.rank →
    ∀ s : Bool, (if s then 1 ≤ P else 1 ≤ Q) →
    ∃ x : W.V, W.hT x x = (if s then 1 else -1) ∧
      ∃ (W' : HSpace D.host.E) (ι : W'.V →ₗ[D.host.E] W.V),
        HSpace.IsIsomEmb W' W ι ∧ LinearMap.range ι = LinearMap.ker (W.hT x) ∧ W'.SigOK ∧
        (∀ τ, W'.sig τ = (if s then (P - 1, Q) else (P, Q - 1))) ∧
        D.vol W' / D.vol W =
          ((2 * Real.pi) ^ W.rank / ((W.rank - 1).factorial : ℝ)) ^ D.R.f *
            ((2 * D.host.v) ^ D.R.f) ^ ((1 : ℝ) / 2 - W.rank) / Formalism.HermitianLatticesTheory.lValEta D.host.E W.rank
end Formalism.MainNotions.StandardLattice


