-- Prove2me | Definitions.hex_34.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealDivEqRelIndex
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealDivEqRelIndex
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T01:03:37.351772+00:00
-- url     : https://prove2.me/theorems/34ec4ae3-77e1-52d4-999a-294569952cd8
-- title:
--   Real Div Eq Rel Index
-- statement:
--   Definitions and structural lemmas for Real Div Eq Rel Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RealDivEqRelIndex.lean

import Mathlib
import Definitions.hex_4d.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_GlobalLocalFactorization
import Definitions.hex_e3.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsOneComb
import Definitions.hex_0a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainPatternIterated
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_98.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EntriesWellDefined
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.IndefiniteRowSideFullHecke.StandardLatticeStabilizers
namespace GlobalTheory.PlaceCompare
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' I : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype I] [DecidableEq I] {c : ℕ}
variable [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.PlaceCompare
end
noncomputable section
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LatPair GlobalTheory.IndefiniteRowSideFullHecke.StandardLatticeStabilizers
namespace GlobalTheory.PlaceCompare
def eX (κ t j : ℕ) : XI κ t j ≃ XIx (Fin κ) (Fin t) j :=
  (Equiv.sumAssoc _ _ _).symm.trans (((Equiv.refl _).sumCongr Fin.revPerm).sumCongr (Equiv.refl _))
def eY (κ t j c : ℕ) : XI κ t j ⊕ Fin c ≃ XIx (Fin κ) (Fin t) j ⊕ Fin c := (eX κ t j).sumCongr (Equiv.refl _)
def ord (κ t : ℕ) {l : ℕ} (j c : ℕ) (h : j + c = l) : Ix (Fin κ ⊕ Fin l) (Fin t) j ≃ XI κ t j ⊕ Fin c :=
  (stdOrd (Fin κ) (Fin t) j c h).trans (eY κ t j c).symm
def labIx {κ t l j : ℕ} : Ix (Fin κ ⊕ Fin l) (Fin t) j → Fin κ ⊕ ℕ ⊕ ℕ × Fin t
  | .inl (.inl a) => .inl a
  | .inl (.inr i) => .inr (.inl (i.val + 1))
  | .inr p => .inr (.inr (p.1.val, p.2))
variable {κ t l j c : ℕ}
def aOrd (h : j + c = l) : Fin κ ⊕ Fin j ⊕ Fin c → Fin κ ⊕ Fin l
  | .inl a => .inl a
  | .inr (.inl s) => .inr ⟨c + (j - 1 - s.val), by omega⟩
  | .inr (.inr i) => .inr ⟨i.val, by omega⟩
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def diagFrame {ι n : Type} [Fintype n] [DecidableEq n] {c : ℕ} (b : ℕ → kˣ) (o : ι ≃ n ⊕ Fin c) : LatFrame k ι (n ⊕ Fin c) :=
  ⟨o, embA n (SplitFlip.diagGL fun i => b (i.val + 1))⟩
variable {s : ℕ} (S : SymData k s κ)
abbrev levelChain (t : ℕ) : Chain k s (XI κ t) (Ix (Fin κ ⊕ Fin (s + 1)) (Fin t) (s + 2)) :=
  Chain.ofType S.P S.μ S.tame (fun j c h => typeFrame S.ϖ (ord κ t j c h)) (LatFrame.refl k _)
variable (s κ t) in

abbrev ramChain (δ : kˣ →* ℂˣ) (hδ : IsTame δ) (η : ℕ → kˣ →* ℂˣ) :
    Chain k s (XI κ t) (Ix (Fin κ ⊕ Fin (s + 1)) (Fin t) (s + 2)) :=
  Chain.ofTwist δ hδ η (fun j c h => plainFrame (ord κ t j c h)) (LatFrame.refl k _)
variable {δ : kˣ →* ℂˣ} (hδ : IsTame δ) (η : ℕ → kˣ →* ℂˣ)
def prodShiftedUnits (b : ℕ → kˣ) (c : ℕ) : kˣ := ∏ i : Fin c, b (i.val + 1)
end GlobalTheory.PlaceCompare
end
noncomputable section
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LatPair GlobalTheory.IndefiniteRowSideFullHecke.StandardLatticeStabilizers
namespace GlobalTheory.PlaceCompare
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
variable {n n' m m' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m]
  [Fintype m'] [DecidableEq m'] {c : ℕ}
abbrev sumE (e : n ≃ m) (c : ℕ) : n ⊕ Fin c ≃ m ⊕ Fin c := e.sumCongr (Equiv.refl _)
section Frames
omit [MeasurableSpace k] [BorelSpace k]
end Frames
structure Renum {s : ℕ} {X X' : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] [∀ j, Fintype (X' j)]
    [∀ j, DecidableEq (X' j)] {Z : Type} [Fintype Z] [DecidableEq Z] (e : ∀ j, X j ≃ X' j) (T : Chain k s X Z)
    (T' : Chain k s X' Z) : Prop where
  mu : T.mu = T'.mu
  bas : ∀ j c h, reGL (sumE (e j) c) (T.bas j c h) = T'.bas j c h
  mem : ∀ j c h g, g ∈ (T.lev j c h).J ↔ reGL (sumE (e j) c) g ∈ (T'.lev j c h).J
  lam : ∀ j c h g hg hg', (T.lev j c h).lam ⟨g, hg⟩ = (T'.lev j c h).lam ⟨reGL (sumE (e j) c) g, hg'⟩
  Phi : ∀ j c h y, T.Phi j c h (y.submatrix (sumE (e (j + 1)) c) (sumE (e j) (c + 1))) = T'.Phi j c h y
end GlobalTheory.PlaceCompare
end


