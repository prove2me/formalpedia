-- Prove2me | Definitions.hex_f2.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpGlMemMIff
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpGlMemMIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:23:45.163624+00:00
-- url     : https://prove2.me/theorems/f2e825f5-e6e8-5f28-a6ac-13120ae687cf
-- title:
--   Cmp Gl Mem MIff
-- statement:
--   Definitions and structural lemmas for Cmp Gl Mem MIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/CmpGlMemMIff.lean

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_50.hex_9a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CompFintype
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_7a.Thm_Formalism_L2_G_Cmp_valUniq_of
import Theorems.hex_6f.hex_4a.Thm_Formalism_L2_G_evInj_pf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.CmpJ
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
abbrev gatCh {p : ℕ} (G : GAtP p) {α : Type} [Fintype α] (inc : α → G.comp) : GAtP p where
  O := G.O
  Kf := G.Kf
  P := G.P
  comp := α
  lev := fun a => G.lev (inc a)
  e := G.e
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
structure Charts (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (T f : ℕ) (bad : Set (HeightOneSpectrum (𝓞 F)))
    (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ) (G : GAtP p) (V : Type) [AddCommGroup V] [Module LL V] where
  Cb : Type
  cmpt : Cb → Type
  [fin : ∀ β, Fintype (cmpt β)]
  eC : (Σ β, cmpt β) ≃ G.comp
  S : Cb → StepLevel F E σ J T f bad
  A : ∀ β, LocAt F E n (gatCh G fun a : cmpt β => eC ⟨β, a⟩)
  cls : Cb → Type
  yc : ∀ β, cls β → UPts σ J (FiniteAdeleRing (𝓞 F) F)
  embV : ∀ β, V →ₛₗ[embLL] (cls β → Frames (gramC J emb) → ℂ)
attribute [instance] Charts.fin
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ} {G : GAtP p} {V : Type} [AddCommGroup V] [Module LL V]
namespace Charts
variable (X : Charts σ J T f bad emb embLL G V) (e : LL →+* G.Kf) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
abbrev gat (β : X.Cb) : GAtP p := gatCh G fun a : X.cmpt β => X.eC ⟨β, a⟩
def cmpB (β : X.Cb) (x : V) : (X.gat β).Fn :=
  cmpC (X.S β) emb embLL (X.gat β) e (X.A β) pos (X.embV β) (X.yc β) x
def cmpGl (x : V) : G.Fn := fun i L => X.cmpB e pos (X.eC.symm i).1 x (X.eC.symm i).2 L
structure Hyp (tE : Tau → E →+* LL) (β : X.Cb) : Prop where

  std : cT (σ : E →+* E) (X.A β).B.1 * J * (X.A β).B.1 = 1

  actB : (X.A β).ActB
  gamU : ∀ i (γ : ((X.gat β).lev i).Γ), (X.A β).gamI i γ ∈ UJ (σ : E →+* E) J
  away : ∀ i (γ : ((X.gat β).lev i).Γ), ∃ κ : (X.S β).U, (X.A β).IsAway i γ κ.1

  ex : ValEx (X.S β) emb embLL (X.gat β) (X.A β) pos (X.embV β) (X.yc β)

  pos_emb : ∀ v (s : Fin (G.P.n' v)) (x : E),
    e (tE (pos ⟨v, s⟩) (if Even s.val then x else σ x)) = G.P.ι v ((G.P.σ v ^ s.val) ((X.A β).iw v x))

  chi : ∀ i (γ : ((X.gat β).lev i).Γ) (κ : (X.S β).U), (X.A β).IsAway i γ κ.1 →
    ∃ r : LL, embLL r = ((X.S β).chi κ : ℂ) ∧ algebraMap G.O G.Kf (((X.gat β).lev i).χ γ : G.O) * e r = 1

  ptEx : PtEx (X.S β) (X.gat β) (X.A β) (X.yc β)
  ptAll : PtAll (X.S β) (X.gat β) (X.A β) (X.yc β)
variable {X e pos}
theorem Hyp.uniq {tE : Tau → E →+* LL} {β : X.Cb} (H : X.Hyp e pos tE β)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) :
    ValUniq (X.S β) emb embLL (X.gat β) (X.A β) pos (X.embV β) (X.yc β) :=
  valUniq_of hc (Formalism.L2.G.evInj_pf emb (X.gat β) (X.A β) pos) H.ptEx
def cmpBL {tE : Tau → E →+* LL} {β : X.Cb} (H : X.Hyp e pos tE β) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) :
    V →ₛₗ[e] (X.gat β).Fn :=
  cmpL (G := X.gat β) (e := e) H.ex (H.uniq hc)
theorem cmpB_add {tE : Tau → E →+* LL} {β : X.Cb} (H : X.Hyp e pos tE β) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    (x y : V) : X.cmpB e pos β (x + y) = X.cmpB e pos β x + X.cmpB e pos β y := (cmpBL H hc).map_add x y
theorem cmpB_smul {tE : Tau → E →+* LL} {β : X.Cb} (H : X.Hyp e pos tE β) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    (a : LL) (x : V) : X.cmpB e pos β (a • x) = e a • X.cmpB e pos β x := (cmpBL H hc).map_smulₛₗ a x
def cmpGlL (tE : Tau → E →+* LL) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (H : ∀ β, X.Hyp e pos tE β) :
    V →ₛₗ[e] G.Fn where
  toFun := X.cmpGl e pos
  map_add' x y := by
    funext i L
    exact congrFun (congrFun (cmpB_add (H (X.eC.symm i).1) hc x y) (X.eC.symm i).2) L
  map_smul' a x := by
    funext i L
    exact congrFun (congrFun (cmpB_smul (H (X.eC.symm i).1) hc a x) (X.eC.symm i).2) L
end Charts
end Formalism.MainNotions.G.CmpJ
end


