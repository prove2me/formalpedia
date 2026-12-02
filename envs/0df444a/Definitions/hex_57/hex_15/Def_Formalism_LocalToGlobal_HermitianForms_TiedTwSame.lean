-- Prove2me | Definitions.hex_57.hex_15.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSame
-- name    : Formalism_LocalToGlobal_HermitianForms_TiedTwSame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:54:27.741655+00:00
-- url     : https://prove2.me/theorems/5715ff6a-5596-571d-9579-aa15aa66ff62
-- title:
--   Tied Tw Same
-- statement:
--   Definitions and structural lemmas for Tied Tw Same, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwSame.lean

import Definitions.hex_60.hex_46.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwLv
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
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
namespace Formalism.L2.Forms
variable {D : D7}
def TwAtT.eU {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} (a : TwAtT Tw u μ) (v : (Tw.A u μ).vT) :
    ((Tw.A u μ).Fv v)ˣ →* ((D.mem u).A.Fv (a.eVT v))ˣ :=
  Units.map ((a.eFv v : (Tw.A u μ).Fv v ≃+* (D.mem u).A.Fv (a.eVT v)) : (Tw.A u μ).Fv v →* (D.mem u).A.Fv (a.eVT v))
set_option maxHeartbeats 1000000 in

structure LvSame {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} (a : TwAtT Tw u μ) (i : ℕ)
    (eC : (D.mem u).C.cls i ≃ (D.chTw u μ).cls i) (eYi : (D.mem u).C.Y i ≃ (D.chTw u μ).Y i)
    (eL : ((D.fm u).lat i).V ≃ₗ[D.what₂.LL] ((Tw.fm u μ).lat i).V) where

  eLv : ∀ v c, (Tw.fm u μ).lv i v (eC c) ≃+ (D.fm u).lv i (a.eVT v) c
  eLv_smul : ∀ v c (r : (Tw.A u μ).Fv v) x, eLv v c (r • x) = a.eFv v r • eLv v c x
  fv : ∀ v c x, a.eFv v ((Tw.fm u μ).fv i v (eC c) x) = (D.fm u).fv i (a.eVT v) c (eLv v c x)
  up : ∀ v c x, (Tw.fm u μ).fv i v (eC c) x = 1 →
    (Tw.fm u μ).up i v (eC c) x = eC ((D.fm u).up i (a.eVT v) c (eLv v c x))
  upT : ∀ v c x, (Tw.fm u μ).fv i v (eC c) x = 1 → ∀ (h : (D.mem u).C.Y i → ℂ) y,
    (Tw.fm u μ).upT i v (eC c) x (fun z => h (eYi.symm z)) (eYi y) = (D.fm u).upT i (a.eVT v) c (eLv v c x) h y

  eLk : ∀ v c, (Tw.fm u μ).lk i v (eC c) ≃+ (D.fm u).lk i (a.eVT v) c
  eLk_smul : ∀ v c (r : (Tw.A u μ).Fv v) x, eLk v c (r • x) = a.eFv v r • eLk v c x
  te : ∀ v c, eLk v c ((Tw.fm u μ).te i v (eC c)) = (D.fm u).te i (a.eVT v) c
  dn : ∀ v c (g : Module.Dual ((Tw.A u μ).Fv v) ((Tw.fm u μ).lk i v (eC c)))
    (g' : Module.Dual ((D.mem u).A.Fv (a.eVT v)) ((D.fm u).lk i (a.eVT v) c)),
    (∀ x, a.eFv v (g x) = g' (eLk v c x)) → g ≠ 0 →
    (Tw.fm u μ).dn i v (eC c) g = eC ((D.fm u).dn i (a.eVT v) c g')
  dnT : ∀ v c (g : Module.Dual ((Tw.A u μ).Fv v) ((Tw.fm u μ).lk i v (eC c)))
    (g' : Module.Dual ((D.mem u).A.Fv (a.eVT v)) ((D.fm u).lk i (a.eVT v) c)),
    (∀ x, a.eFv v (g x) = g' (eLk v c x)) → g ≠ 0 → ∀ (h : (D.mem u).C.Y i → ℂ) y,
    (Tw.fm u μ).dnT i v (eC c) g (fun z => h (eYi.symm z)) (eYi y) = (D.fm u).dnT i (a.eVT v) c g' h y
  dil : ∀ v r c, (Tw.fm u μ).dil i v r (eC c) = eC ((D.fm u).dil i (a.eVT v) (a.eU v r) c)
  dilT : ∀ v r c (h : (D.mem u).C.Y i → ℂ) y,
    (Tw.fm u μ).dilT i v r (eC c) (fun z => h (eYi.symm z)) (eYi y) = (D.fm u).dilT i (a.eVT v) (a.eU v r) c h y
  bw : ∀ w, D.what₂.places.resChar w = (D.mem u).A.T → (D.fm u).seenP w = true →
    ∀ v x, eL x ∈ (Tw.fm u μ).Bw i w v ↔ x ∈ (D.fm u).Bw i w (a.eVT v)
variable {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
structure TwLvSame {Tw : TwForms D} {T : Formalism.L2.Herm.TwChTied D inQ} {F : ∀ u, FormsTied D u} (W : TwFormsTied D Tw T F) where
  step0 : ∀ u μ, LvSame (W.atT u μ) 0 (T.eCls0 u μ) (T.eY u μ 0 (Nat.zero_le _)) (Tw.e0 u μ)
  mu0 : ∀ u i (hi : i ≤ D.R.m), LvSame (W.atT u D.what₂.mu0) i (Formalism.L2.Herm.clsCast D u i) (Formalism.L2.Herm.yCast D u i) (Tw.eMu0 u i hi)
end Formalism.L2.Forms
end


