-- Prove2me | Definitions.hex_aa.hex_46.Def_Formalism_LocalToGlobal_HermitianForms_TiedTw
-- name    : Formalism_LocalToGlobal_HermitianForms_TiedTw
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:58.4313+00:00
-- url     : https://prove2.me/theorems/aa464548-4ad9-5781-b8ae-c5a20f4fad70
-- title:
--   Tied Tw
-- statement:
--   Definitions and structural lemmas for Tied Tw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTw.lean

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_d0.hex_b1.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCJoint
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
structure TwAtT (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) where

  eVT : (Tw.A u μ).vT ≃ (D.mem u).A.vT

  eFv : ∀ v, (Tw.A u μ).Fv v ≃+* (D.mem u).A.Fv (eVT v)
  psiT : ∀ v x, (Tw.A u μ).psiT v x = (D.mem u).A.psiT (eVT v) (eFv v x)
  rhoT : ∀ v a φ, (Tw.A u μ).rhoT v a (D.e0Tw u μ φ) =
    D.e0Tw u μ ((D.mem u).A.rhoT (eVT v) (Units.map ((eFv v : (Tw.A u μ).Fv v ≃+* (D.mem u).A.Fv (eVT v)) : (Tw.A u μ).Fv v →* (D.mem u).A.Fv (eVT v)) a) φ)
  Mu0 : (Tw.A u μ).Mu0 = (D.mem u).A.Mu0.map (D.e0Tw u μ : _ →ₗ[ℂ] _)
  duStar : (Tw.A u μ).duStar = (D.mem u).A.duStar
  Dstar : (Tw.A u μ).Dstar = (D.mem u).A.Dstar
  GamP : (Tw.A u μ).GamP = (D.mem u).A.GamP

  tauOf : ∀ w, D.what₂.places.resChar w = (D.mem u).A.T → ∀ v, (Tw.fm u μ).tauOf w v = (D.fm u).tauOf w (eVT v)
  seenP : ∀ w, D.what₂.places.resChar w = (D.mem u).A.T → (Tw.fm u μ).seenP w = (D.fm u).seenP w
def TwAtT.eV {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} (a : TwAtT Tw u μ) (At : AtTTied u) :
    (Tw.A u μ).vT ≃ PlT D u := a.eVT.trans At.eV
def TwAtT.res {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} (a : TwAtT Tw u μ) (At : AtTTied u) (v : (Tw.A u μ).vT) :
    𝓞 D.host.E →+* (Tw.A u μ).Fv v := ((a.eFv v).symm : _ →+* _).comp (At.res (a.eVT v))
variable {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
def okQ (D : D7) (Q : Finset (HeightOneSpectrum (𝓞 D.host.F))) (w : D.what₂.places.Pl) : Prop :=
  ∀ v ∈ Q, ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∉ v.asIdeal
def twY (T : Formalism.L2.Herm.TwChTied D inQ) (F : ∀ u, FormsTied D u) (u : D.what₂.Word) (μ : D.what₂.Tup) (i : ℕ) (hi : i ≤ D.R.m) :
    (D.chTw u μ).Y i ≃ Fr D i hi :=
  (T.eY u μ i hi).symm.trans ((F u).val i hi).eY
set_option maxHeartbeats 4000000 in

structure TwFormsTied (D : D7) (Tw : TwForms D) {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
    (T : Formalism.L2.Herm.TwChTied D inQ) (F : ∀ u, FormsTied D u) where

  atT : ∀ u μ, TwAtT Tw u μ

  ch : ∀ (u : D.what₂.Word) (μ : D.what₂.Tup), μ ≠ D.what₂.mu0 → ∀ (i : ℕ), 1 ≤ i → ∀ (hm : i ≤ D.R.m) (β : T.Ch u μ i),
    LevelChart D (D.mem u).A.T (badQ D (T.Q μ)) i hm
      (fun c : {c // T.chOf u μ i c = β} => (D.chTw u μ).stab i c.1) (fun c => latCrd D i hm (T.lat u μ i c.1))

  car : ∀ u μ (hμ : μ ≠ D.what₂.mu0) i (h1 : 1 ≤ i) (hm : i ≤ D.R.m) (β : T.Ch u μ i),
    SameCar (rankN D i hm) (T.lev u μ i h1 hm β).Lb (ch u μ hμ i h1 hm β).lev.Lb
      (T.lev u μ i h1 hm β).Uloc (ch u μ hμ i h1 hm β).lev.Uloc (T.lev u μ i h1 hm β).U (ch u μ hμ i h1 hm β).lev.U
      (fun c => ((T.cls u μ hμ i h1 hm β).y c).1) (fun c => ((ch u μ hμ i h1 hm β).y c).1)
      (fun c s => ((T.cls u μ hμ i h1 hm β).stabI c s).1) (fun c s => ((ch u μ hμ i h1 hm β).stabI c s).1)

  chi_fin : ∀ u μ hμ i h1 hm β, ∃ n : ℕ, 0 < n ∧ ∀ κ, (ch u μ hμ i h1 hm β).lev.chi κ ^ n = 1

  chi_off : ∀ u μ hμ i h1 hm β (κ : (ch u μ hμ i h1 hm β).lev.U) (κ' : ((F u).cls i hm).lev.U), κ.1 = κ'.1 →
    (∀ v ∈ T.Q μ, bc (prV (E := D.host.E) v) κ.1 = 1) → (ch u μ hμ i h1 hm β).lev.chi κ = ((F u).cls i hm).lev.chi κ'

  chiJ : ∀ u μ (h : 1 ≤ D.R.m - 1), (T.levJ u μ h).U →* ℂˣ
  chiJ_eq : ∀ u μ hμ (h : 1 ≤ D.R.m - 1) β (κ : (T.levJ u μ h).U)
    (κ' : (ch u μ hμ (D.R.m - 1) h (Nat.sub_le _ _) β).lev.U), κ'.1 = reGL (rankN D (D.R.m - 1) (Nat.sub_le _ _)) _ κ.1 →
    (ch u μ hμ (D.R.m - 1) h (Nat.sub_le _ _) β).lev.chi κ' = chiJ u μ h κ

  val : ∀ u μ hμ i h1 hm, ValuationCompatibleChart (Tw.fm u μ) (twY T F u μ i hm) (okQ D (T.Q μ)) (T.chOf u μ i)
    (lat := fun c => latCrd D i hm (T.lat u μ i c)) (ch u μ hμ i h1 hm)

  dil : ∀ u μ hμ i h1 hm, DilationCompatibleChart (Tw.fm u μ) (twY T F u μ i hm) ((atT u μ).eV (F u).atT) (T.chOf u μ i)
    (lat := fun c => latCrd D i hm (T.lat u μ i c)) (ch u μ hμ i h1 hm)

  ipV : ∀ u μ i hi, IpVTieG (Tw.fm u μ) (twY T F u μ i hi)

  norm : ∀ u μ i hi, NormTieG (Tw.fm u μ) (twY T F u μ i hi)

  twisted_e0_at_mu0_eq_eMu0 : ∀ u x, Tw.e0 u D.what₂.mu0 x = Tw.eMu0 u 0 (Nat.zero_le _) x
end Formalism.L2.Forms
end


