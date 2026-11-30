-- Prove2me | Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T19:07:36.523398+00:00
-- url     : https://prove2.me/theorems/199d4f30-fb05-43a2-90fd-7704b0c0cc57
-- title:
--   Period Pairing Unit Lattice
-- statement:
--   Definitions and structural lemmas for Period Pairing Unit Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodPairingUnitLattice.lean

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice
open Formalism.BasicNotions NumberField
section Generic
variable {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (emb : LL →+* ℂ) (Pl : Rows.Places LL)
  (Λ Λ' : HLat LL) (per : Λ.V → Λ'.V → ℂ)
def Rational : Prop := ∀ x z, ∃ y : LL, emb y = per x z
def IntegralUpTo (n : ℕ) : Prop :=
  ∀ (w : Pl.Pl), ∀ x ∈ locW Pl w Λ.L, ∀ z ∈ locW Pl w Λ'.L, ∀ y : LL, emb y = per x z →
    (n : LL) * y ∈ intW Pl w
def CauchySchwarz : Prop :=
  ∀ (v : InfinitePlace LL) x z, ∀ y : LL, emb y = per x z →
    v y ≤ Formalism.HermitianLatticesTheory.normAt Λ.b Λ.X v x * Formalism.HermitianLatticesTheory.normAt Λ'.b Λ'.X v z
def IsClassSumPairing (n : ℕ) : Prop :=
  Rational emb Λ Λ' per ∧ IntegralUpTo emb Pl Λ Λ' per n ∧ CauchySchwarz emb Λ Λ' per
def Nondegenerate : Prop := (∀ x, (∀ z, per x z = 0) → x = 0) ∧ ∀ z, (∀ x, per x z = 0) → z = 0
def unitLat (LL : Type) [Field LL] [NumberField LL] [StarRing LL] : HLat LL where
  V := LL
  ι := Unit
  b := Module.Basis.singleton Unit LL
  X := fun _ => 1
  L := LinearMap.range (Algebra.linearMap (𝓞 LL) LL)
example : Rational emb (unitLat LL) (unitLat LL) (fun x z : LL => emb (x * z)) ∧
    CauchySchwarz emb (unitLat LL) (unitLat LL) (fun x z : LL => emb (x * z)) := by
  refine ⟨fun x z => ⟨_, rfl⟩, fun v (x : LL) (z : LL) y hy => ?_⟩
  have hy' : y = x * z := emb.injective hy
  have key : ∀ a : LL, Formalism.HermitianLatticesTheory.normAt (unitLat LL).b (unitLat LL).X v a = v a := by
    intro a
    show Real.sqrt (∑ i : Unit, ‖Matrix.mulVec (1 : Matrix Unit Unit ℂ)⁻¹
      (Formalism.HermitianLatticesTheory.vecAt (Module.Basis.singleton Unit LL) v a) i‖ ^ 2) = v a
    rw [inv_one, Matrix.one_mulVec]
    simp [Formalism.HermitianLatticesTheory.vecAt, InfinitePlace.norm_embedding_eq]
  rw [hy', key, key, map_mul]
end Generic
variable (D : D7)
def per0 (A : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
    (x : (D.fm u).ptLat.V) (z : (A.MtH D.what₂.mu0).V) : ℂ :=
  (D.mem u).P.period ((D.fm u).ptEmb x) ((D.eMt u).symm (A.jAmb D.what₂.mu0 z))
def perTw (Tw : TwForms D) (A : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (x : (Tw.fm u μ).ptLat.V) (z : (A.MtH μ).V) : ℂ :=
  (D.PTw u μ).period ((Tw.fm u μ).ptEmb x) ((D.eMtTw u μ).symm (A.jAmb μ z))
def PeriodPairing0 (A : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word) : Prop :=
  IsClassSumPairing D.what₂.embLL D.what₂.places (D.fm u).ptLat (A.MtH D.what₂.mu0) (per0 D A u) (D.mem u).C.DGam
def PeriodPairingAt (Tw : TwForms D) (A : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word) (μ : D.what₂.Tup) : Prop :=
  IsClassSumPairing D.what₂.embLL D.what₂.places (Tw.fm u μ).ptLat (A.MtH μ) (perTw D Tw A u μ) (D.chTw u μ).DGam
def PeriodPairingTw (Tw : TwForms D) (A : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word) : Prop :=
  ∀ μ, DV.Used D μ → μ ≠ D.what₂.mu0 → PeriodPairingAt D Tw A u μ
def PeriodPairing (Tw : TwForms D) (A : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word) : Prop :=
  PeriodPairing0 D A u ∧ PeriodPairingTw D Tw A u
end GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice


