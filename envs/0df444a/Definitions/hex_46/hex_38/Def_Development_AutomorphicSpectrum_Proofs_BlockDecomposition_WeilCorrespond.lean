-- Prove2me | Definitions.hex_46.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCorrespond
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCorrespond
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:41:50.003478+00:00
-- url     : https://prove2.me/theorems/46386694-8e10-52ca-b1bb-ee2fefc06e14
-- title:
--   Weil Correspond
-- statement:
--   Definitions and structural lemmas for Weil Correspond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilCorrespond.lean

import Mathlib
import Definitions.hex_cd.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralsAgreeOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.CompanionTheory.AgreeO
namespace GlobalTheory.CompanionTheory.AgreeO.Read
def BaseChars : Prop :=
  ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (W W₁ X : HSp D) (α β : (AE D)ˣ →* Circle),
    IsTriple W W₁ X α β → ∀ (emb : ∀ w : InfinitePlace D.host.F, GlobalTheory.AdelicU.EmbOver D.host.E w)
      (τ : InfinitePlace D.host.F → D.what₂.Tau), Function.Bijective τ → (∀ w x, (emb w).1 x = conj (tauE D (τ w) x)) →
    ∃ (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base D.host.F D.host.E) (Xc : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars D.host.F D.host.E),
      Bs.ψ = ψ ∧ Bs.emb = emb ∧ Xc.α = α ∧ Xc.β = β ∧ Bs.IsGood D.sp.cm.sig ∧ Xc.IsGood Bs W.rank W₁.rank ∧
        ∀ w, ((W.rank + W₁.rank : ℕ) : ℤ) < Bs.mα w - Bs.mβ w
def SkewSpace : Prop :=
  ∀ (D : D7) (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base D.host.F D.host.E) (τ : InfinitePlace D.host.F → D.what₂.Tau),
    (∀ w x, (Bs.emb w).1 x = conj (tauE D (τ w) x)) → ∀ (X : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin X.rank → D.host.E))
      (s : D.what₂.Tau → Matrix (Fin X.rank) (Fin X.rank) ℂ) (q d : ℕ) (e : Fin X.rank ≃ Fin d), IsSelfDualC X Λ →
      (∀ τ', IsCartanInv (gramAt D X τ') (s τ')) → (∀ τ', Formalism.UG.HasSignature (gramAt D X τ') (X.rank - q) q) → q ≤ X.rank →
      ∃ Z : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc D.host.F D.host.E d, Z.J = skewJ X e ∧ (∀ w, Z.θ w = (reindex e e (s (τ w))).map conj) ∧
        Z.IsSkew D.sp.cm.sig Bs (d - q) q
def ConjDomain : Prop :=
  ∀ (D : D7) (M : HSp D) (J : Matrix (Fin M.rank) (Fin M.rank) D.host.E) (c : D.host.E) (h : J = c • M.gram), c ≠ 0 →
    ∀ (ν : Measure (GA D M)) (𝓕 : Set (GA D M)), IsHaarFD M ν 𝓕 →
      IsFundamentalDomain (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ratU D.sp.cm.sig J) (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU M c h '' 𝓕)
        (ν.map (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU M c h))
def ThetaBij : Prop :=
  ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base D.host.F D.host.E), Bs.ψ = ψ →
    Bs.IsGood D.sp.cm.sig → ∀ (ε : Bool) (M X : HSp D) {d : ℕ} (e : Fin X.rank ≃ Fin d)
      (Y : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc D.host.F D.host.E M.rank) (Z : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc D.host.F D.host.E d) (r s r' s' : ℕ),
      Y.IsHerm D.sp.cm.sig Bs r s → Z.IsSkew D.sp.cm.sig Bs r' s' →
      Y.J = (if ε then (1 : D.host.E) else -1) • M.gram → Z.J = skewJ X e →
      ∀ Mo : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Model D.sp.cm.sig Y Z, Mo.IsGood ψ →
      (∀ Φ ∈ GlobalTheory.WeilM.schA D.host.F (Fin M.rank × Fin d), IsThetaFunO ψ (sgn ε M) X (thetaOf (ε := ε) e Mo ψ Φ)) ∧
      (∀ f, IsThetaFunO ψ (sgn ε M) X f → ∃ Φ ∈ GlobalTheory.WeilM.schA D.host.F (Fin M.rank × Fin d), thetaOf (ε := ε) e Mo ψ Φ = f) ∧
      ∀ Φ ∈ GlobalTheory.WeilM.schA D.host.F (Fin M.rank × Fin d), ∀ Φ' ∈ GlobalTheory.WeilM.schA D.host.F (Fin M.rank × Fin d),
        thetaOf (ε := ε) e Mo ψ Φ = thetaOf (ε := ε) e Mo ψ Φ' → Φ = Φ'
def WeilCorrespond : Prop :=
  ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base D.host.F D.host.E), Bs.ψ = ψ →
    Bs.IsGood D.sp.cm.sig → ∀ (ε : Bool) (M X : HSp D) {d : ℕ} (e : Fin X.rank ≃ Fin d)
      (Y : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc D.host.F D.host.E M.rank) (Z : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc D.host.F D.host.E d) (r s r' s' : ℕ),
      0 < M.rank → 0 < d → Y.IsHerm D.sp.cm.sig Bs r s → Z.IsSkew D.sp.cm.sig Bs r' s' →
      ∀ (c : D.host.E) (hc : c = if ε then (1 : D.host.E) else -1) (hY : Y.J = c • M.gram) (hZ : Z.J = skewJ X e)
        (Mo : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Model D.sp.cm.sig Y Z), Mo.IsGood ψ →
      ∀ (χ χ' : (AE D)ˣ →* Circle) (ω : WRep M X) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep D.sp.cm.sig Y Z),
        IsWeil ψ ε M X χ χ' ω → Mo.IsWeil ψ χ χ' om →
        ∀ g h, ∀ Φ ∈ GlobalTheory.WeilM.schA D.host.F (Fin M.rank × Fin d),
          thetaOf (ε := ε) e Mo ψ (om (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU M c hY g, skewU X e hZ h) Φ) = ω (g, h) (thetaOf (ε := ε) e Mo ψ Φ)
end GlobalTheory.CompanionTheory.AgreeO.Read
end


