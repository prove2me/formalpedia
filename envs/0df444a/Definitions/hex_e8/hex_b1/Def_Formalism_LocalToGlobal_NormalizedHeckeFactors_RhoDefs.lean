-- Prove2me | Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:32:07.158308+00:00
-- url     : https://prove2.me/theorems/e8b1d5bb-dd2b-560d-b499-ef44817a165e
-- title:
--   Rho Defs
-- statement:
--   Definitions and structural lemmas for Rho Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RhoDefs.lean

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
namespace Formalism.L2.NR
section frame
variable {E Ω L : Type} [Field E] [Field Ω] [Algebra E Ω] [Field L]
def FrameOver (j : E ≃+* L) (k : AlgebraicClosure L ≃+* Ω) : Prop :=
  ∀ x : E, k (algebraMap L (AlgebraicClosure L) (j x)) = algebraMap E Ω x
def toRec (j : E ≃+* L) (k : AlgebraicClosure L ≃+* Ω) (hk : FrameOver j k) :
    (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* (Ω ≃ₐ[E] Ω) where
  toFun σ := AlgEquiv.ofRingEquiv (f := (k.symm.trans (σ : AlgebraicClosure L ≃+* AlgebraicClosure L)).trans k)
    (fun x => by
      simp only [RingEquiv.trans_apply]
      rw [← hk x, RingEquiv.symm_apply_apply]
      simp)
  map_one' := by
    ext x
    simp
  map_mul' σ τ := by
    ext x
    simp
def ofRec (j : E ≃+* L) (k : AlgebraicClosure L ≃+* Ω) (hk : FrameOver j k) :
    (Ω ≃ₐ[E] Ω) →* (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) where
  toFun g := AlgEquiv.ofRingEquiv (f := (k.trans (g : Ω ≃+* Ω)).trans k.symm)
    (fun y => by
      have h := hk (j.symm y)
      rw [RingEquiv.apply_symm_apply] at h
      simp only [RingEquiv.trans_apply]
      rw [h]
      simp only [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
      rw [← h, RingEquiv.symm_apply_apply])
  map_one' := by
    ext x
    simp
  map_mul' σ τ := by
    ext x
    simp
end frame
def reindexGL {R : Type} [CommRing R] {a b : ℕ} (h : a = b) : GL (Fin a) R →* GL (Fin b) R :=
  Units.map (Matrix.reindexAlgEquiv R R (finCongr h)).toAlgHom.toRingHom.toMonoidHom
def IsRepOfSigI (D : D7) (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) (b : ℕ) (Sig : List (Formalism.BasicNotions.Part D.naut.CG))
    (ρ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin b) (Qbar ℓ)) : Prop :=
  Continuous (fun g => ((ρ g : GL (Fin b) (Qbar ℓ)) : Matrix (Fin b) (Fin b) (Qbar ℓ))) ∧
  Formalism.MainNotions.N.IsSSRep ρ ∧
  ∀ᶠ w in Filter.cofinite, ∀ (B : ValuationSubring D.nd.Om) (σ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om),
    IsPlaceOver (F := D.host.E) B w → IsFrob (F := D.host.E) B (normV w) σ →
    ((ρ σ : GL _ _) : Matrix (Fin b) (Fin b) (Qbar ℓ)).charpoly.map ι.toRingHom =
      Formalism.MainNotions.N.galPol D.naut (D.naut.lpTw (Formalism.MainNotions.N.isoLoc D.nd D.naut Sig w) ((1 - (b : ℝ)) / 2))
def IsRepOfSigQ (D : D7) (i : D.nd.Loc) (b : ℕ) (Sig : List (Formalism.BasicNotions.Part D.naut.CG))
    (ρ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin b) (Qbar (D.nd.l i))) : Prop :=
  IsRepOfSigI D (D.nd.l i) (D.naut.iotaQC i) b Sig ρ
def IsRepOfSigSh (D : D7) (i : D.nd.Loc) (b : ℕ) (sh : ℝ) (Sig : List (Formalism.BasicNotions.Part D.naut.CG))
    (ρ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin b) (D.nd.O i)) : Prop :=
  Continuous (fun g => ((ρ g : GL (Fin b) (D.nd.O i)) : Matrix (Fin b) (Fin b) (D.nd.O i))) ∧
  Formalism.MainNotions.N.IsSSRep (Formalism.MainNotions.N.mapRep (algebraMap (D.nd.O i) (Formalism.MainNotions.N.Kf D.nd i)) ρ) ∧
  ∀ᶠ w in Filter.cofinite, ∀ (B : ValuationSubring D.nd.Om) (σ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om),
    IsPlaceOver (F := D.host.E) B w → IsFrob (F := D.host.E) B (normV w) σ →
    ((ρ σ : GL _ _) : Matrix (Fin b) (Fin b) (D.nd.O i)).charpoly.map (Formalism.MainNotions.N.iotaO D.nd D.naut i) =
      Formalism.MainNotions.N.galPol D.naut (D.naut.lpTw (Formalism.MainNotions.N.isoLoc D.nd D.naut Sig w) sh)
def InducesPl (D : D7) (lam : D.what₂.places.Pl) {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) : Prop :=
  ∀ x : D.what₂.LL, 0 ≤ D.what₂.places.val lam x ↔ ‖ι.symm (D.what₂.embLL x)‖ ≤ 1
def IsRedQ {ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] (κ : Qbar ℓ → k) : Prop :=
  κ 1 = 1 ∧ (∀ x y : Qbar ℓ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → κ (x + y) = κ x + κ y ∧ κ (x * y) = κ x * κ y) ∧
    ∀ x : Qbar ℓ, ‖x‖ ≤ 1 → (κ x = 0 ↔ ‖x‖ < 1)
def twistRep {Γ K : Type} [Group Γ] [CommRing K] {n : ℕ} (ρ : Γ →* GL (Fin n) K) (χ : Γ →* Kˣ) :
    Γ →* GL (Fin n) K where
  toFun g := Units.map (algebraMap K (Matrix (Fin n) (Fin n) K)).toMonoidHom (χ g) * ρ g
  map_one' := by simp
  map_mul' g h := by
    have key : ∀ (c : K) (M : Matrix (Fin n) (Fin n) K),
        (algebraMap K (Matrix (Fin n) (Fin n) K)).toMonoidHom c * M = M * (algebraMap K (Matrix (Fin n) (Fin n) K)).toMonoidHom c :=
      fun c M => Algebra.commutes c M
    ext1
    simp only [map_mul, Units.val_mul, Units.coe_map, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← key]
def IsConjRep {Γ K : Type} [Group Γ] [CommRing K] {n : ℕ} (ρ₁ ρ₂ : Γ →* GL (Fin n) K) : Prop :=
  ∃ P : GL (Fin n) K, ∀ g, ρ₁ g = P * ρ₂ g * P⁻¹
theorem one_le_r (D : D7) : 1 ≤ D.R.r := by
  have := D.R.two_le_m
  show 1 ≤ D.R.k + D.R.m - 1
  omega
def GalRepEx (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (a : ℕ), 1 ≤ a → ∀ π : D.naut.CG a, D.naut.csd π → D.naut.ralg π →
    ∃ ρ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin a) (Qbar (D.nd.l i)), IsRepOfSigQ D i a [⟨a, π, 1⟩] ρ
def ClassFieldHeckeAlgebraic (D : D7) : Prop :=
  ∀ i (χ : D.naut.CG 1) (s : ℝ), (∀ τ : D.host.E →+* ℂ, ∀ z ∈ D.naut.infG χ τ, ∃ k : ℤ, z + (s : ℂ) = (k : ℂ)) →
    ∃ ρ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin 1) (Qbar (D.nd.l i)), Formalism.MainNotions.SumRepresentations.At.ContQ D.nd i ρ ∧
      (∀ w, w ∉ placesOver D.host.E (D.nd.l i) → D.naut.wdOf i ρ w = D.naut.lpTw (D.naut.locG χ w) s) ∧
      ∀ w ∈ placesOver D.host.E (D.nd.l i), D.naut.IsdRW i ρ w ∧ D.naut.wdOf i ρ w = D.naut.lpTw (D.naut.locG χ w) s ∧
        ∀ τ, Formalism.MainNotions.N.InducesW D.nd i τ w → (D.naut.jumpsW i ρ τ).map (fun n : ℤ => (n : ℂ)) =
          (D.naut.infG χ ((D.naut.iotaQC i).toRingHom.comp τ)).map (fun z => -(z + (s : ℂ)))
def EtaShiftInt (D : D7) : Prop :=
  ∀ τ : D.host.E →+* ℂ, ∀ z ∈ D.naut.infG D.naut.etaTinv τ, ∃ k : ℤ, z + ((-(D.R.t : ℝ) / 2 : ℝ) : ℂ) = (k : ℂ)
def RowPar (D : D7) : Prop :=
  ∀ (i : D.nd.Loc) (σ : D.what₂.FT), D.what₂.isot (D.nd.j i) σ ≠ ⊥ → ∃ Sig : List (Part D.naut.CG),
    Formalism.MainNotions.N.HasParamW D.nd D.naut i σ Sig ∧ (D.nd.goodRow σ → ∀ p ∈ Sig, D.naut.csd p.π ∧ D.naut.ralg p.π)
def IsRowPar (D : D7) (a : D.nd.Loc) (σ : D.what₂.FT) (Sig : List (Part D.naut.CG)) : Prop :=
  Formalism.MainNotions.N.HasParamW D.nd D.naut a σ Sig ∧ (D.nd.goodRow σ → ∀ p ∈ Sig, D.naut.csd p.π ∧ D.naut.ralg p.π)
def rowSig (D : D7) (a : D.nd.Loc) (σ : D.what₂.FT) : List (Part D.naut.CG) :=
  Classical.epsilon (IsRowPar D a σ)
def rowRho (D : D7) (hG : GalRepEx D) (a : D.nd.Loc) (π : D.naut.CG D.R.r) (hc : D.naut.csd π) (hr : D.naut.ralg π) :
    Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin D.R.r) (Qbar (D.nd.l a)) :=
  Classical.choose (hG a D.R.r (one_le_r D) π hc hr)
def etaChar (D : D7) (hC : ClassFieldHeckeAlgebraic D) (hη : EtaShiftInt D) (a : D.nd.Loc) : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (Qbar (D.nd.l a))ˣ :=
  Matrix.GeneralLinearGroup.det.comp (Classical.choose (hC a D.naut.etaTinv (-(D.R.t : ℝ) / 2) hη))
def rhoOfRow (D : D7) (hG : GalRepEx D) (hC : ClassFieldHeckeAlgebraic D) (hη : EtaShiftInt D) (a : D.nd.Loc)
    (π : D.naut.CG D.R.r) (hc : D.naut.csd π) (hr : D.naut.ralg π) :
    Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin D.R.r) (Qbar (D.nd.l a)) :=
  twistRep (rowRho D hG a π hc hr) (etaChar D hC hη a)
end Formalism.L2.NR


