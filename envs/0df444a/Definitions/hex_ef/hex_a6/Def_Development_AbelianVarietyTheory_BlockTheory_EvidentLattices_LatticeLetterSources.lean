-- Prove2me | Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
-- name    : Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T13:22:52.734172+00:00
-- url     : https://prove2.me/theorems/efa61c2d-a341-5688-bde5-3b0d7240ecf8
-- title:
--   Lattice Letter Sources
-- statement:
--   Definitions and structural lemmas for Lattice Letter Sources, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/EvidentLattices/LatticeLetterSources.lean

import Mathlib
import Definitions.hex_4f.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamObj
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticeLetterSources
section Letters
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] {H : Host E} {l : Level H}
  {c : Coeff l} {nΨ n' : ℕ}
abbrev FinalTheorems (o : LamObj c nΨ n') : Type := (Fin o.xΨ.P.g × Fin nΨ) ⊕ (Fin o.x'.P.g × Fin n')
def FinalTheorems.chr {o : LamObj c nΨ n'} : FinalTheorems o → (E →+* ℂ)
  | .inl s => (o.τΨ s.1).1
  | .inr s => (o.τ' s.1).1
def FinalTheorems.copy {o : LamObj c nΨ n'} : FinalTheorems o → ℕ
  | .inl s => s.2
  | .inr s => s.2
def FinalTheorems.line {o : LamObj c nΨ n'} : FinalTheorems o → MLine o.K₁
  | .inl s => o.ℓΨ s.1
  | .inr s => o.ℓ' s.1
def FinalTheorems.img {o : LamObj c nΨ n'} : FinalTheorems o → (Sp (DualNumber o.K₁) ⟶ o.B.A.left)
  | .inl s => (o.xΨ.v s.1).left ≫ o.φΨg ≫ (o.φΨ s.2).left
  | .inr s => (o.x'.v s.1).left ≫ o.φ'g ≫ (o.φ' s.2).left
structure LamLetters (o : LamObj c nΨ n') : Type where
  m : (E →+* ℂ) → ℕ
  e : (Σ τ : E →+* ℂ, Fin (m τ)) ≃ Fin o.xB.P.g
  src : Fin o.xB.P.g → FinalTheorems o
  U : Matrix (Fin o.xB.P.g) (Fin o.xB.P.g) o.K₁
  ℓ : Fin o.xB.P.g → MLine o.K₁
variable {o : LamObj c nΨ n'}
def LamLetters.IsLetter (L : LamLetters o) (k : Fin o.xB.P.g) (w : epsR o.K₁ ⟶ o.xB.P.A) : Prop :=
  w.left ≫ o.φB = (L.src k).img
def LamLetters.IsEvident (L : LamLetters o) : Prop :=
  Function.Bijective L.src ∧
  (∀ (τ : E →+* ℂ) (i : Fin (L.m τ)), (L.src (L.e ⟨τ, i⟩)).chr = τ ∧ (L.src (L.e ⟨τ, i⟩)).copy = (i : ℕ)) ∧
  ∀ k, L.ℓ k = (L.src k).line
def LamLetters.IsGood (L : LamLetters o) : Prop :=
  L.IsEvident ∧ ∀ k, ∃ w : epsR o.K₁ ⟶ o.xB.P.A, L.IsLetter k w ∧ IsLieComb (L.U k) o.xB.v w
open Classical in

def blockSize (H : Host E) (nΨ n' : ℕ) (τ : E →+* ℂ) : ℕ := if τ (H.rt : E) = H.rt0 then nΨ else n'
open Classical in

def srcAt (o : LamObj c nΨ n') (p : Σ τ : E →+* ℂ, Fin (blockSize H nΨ n' τ)) : FinalTheorems o :=
  if h : p.1 (H.rt : E) = H.rt0 then .inl (o.τΨ.symm ⟨p.1, h⟩, p.2.cast (if_pos h))
  else .inr (o.τ'.symm ⟨p.1, h⟩, p.2.cast (if_neg h))
end Letters
section Point
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
abbrev CMObj (Dw : Datum H) (c : Coeff l) : Type 1 :=
  letI := H.starRing
  LamObj c Dw.p Dw.q
def IsTie (o : CMObj Dw c) (y : letI := H.starRing; FrPt Xo c o.K₁)
    (eY : letI := H.starRing; o.xB.P.A.left ⟶ Xo.univ.t.G.left) : Prop :=
  letI := H.starRing
  IsGrpPullback o.xB.P.A Xo.univ.t.G y.x eY ∧
  (∀ a : 𝓞 E, ∃ α : o.xB.P.A ⟶ o.xB.P.A,
    α.left ≫ o.φB = o.φB ≫ (o.oa.act a).left ∧ α.left ≫ eY = eY ≫ (Xo.univ.t.act.act a).left) ∧
  ∃ (he : eSec o.xB.P.A ≫ eY = y.x ≫ eSec Xo.univ.t.G)
    (w : LB.Iso o.xB.P.L (Xo.univ.t.PP.L.pull eY)) (s₁ : LB.Sec (Xo.univ.t.PP.L.pull eY))
    (g : o.xB.P.A.left ⟶ Gx y.x),
    w.IsGen ∧
    LB.Gen.Maps (LB.linCombIso w (K := PUnit.{1}) (fun _ => eSec o.xB.P.A) (fun _ => 1)) o.xB.rig
      (rigPullOf eY y.x he Xo.univ.t.PP.L Xo.univ.t.PP.rig) ∧
    IsoMaps w o.xB.th s₁ ∧
    g ≫ gxFst y.x = eY ∧ g ≫ gxSnd y.x = o.xB.P.A.hom ∧
    ∀ j, ∃ h : (Xo.univ.t.PP.L.pull eY).U j ≤ g ⁻¹ᵁ (PPx y.x).U (fun _ => j PUnit.unit),
      s₁.f j = (g.appLE _ _ h).hom (y.s.f (fun _ => j PUnit.unit))
def LamPtClauses {σ₀ : c.F →+* ℂ} {r : ℕ} (Un : Unf Xo c σ₀ r) (k : Un.Comp) (x₀ : (Un.X k).dom) (La : ℝ)
    (o : CMObj Dw c) (L : letI := H.starRing; LamLetters o) (σ₁ : letI := H.starRing; o.K₁ →+* ℂ)
    (y : letI := H.starRing; FrPt Xo c o.K₁) (eY : letI := H.starRing; o.xB.P.A.left ⟶ Xo.univ.t.G.left) : Prop :=
  letI := H.starRing
  LamObjGood o (fdeg E) La ∧ L.IsGood ∧ (∀ τ, L.m τ ≤ r) ∧
  σ₁.comp (algebraMap c.F o.K₁) = σ₀ ∧
  IsTie o y eY ∧
  (∀ (τ : E →+* ℂ) (i : Fin (Dw.mult τ)), ∃ (i' : Fin (L.m τ)) (w : epsR o.K₁ ⟶ o.xB.P.A),
    (i' : ℕ) = (i : ℕ) ∧ L.IsLetter (L.e ⟨τ, i'⟩) w ∧ w.left ≫ eY = y.u τ i) ∧
  spMap (show o.K₁ →+* CAt σ₀ from σ₁) ≫ y.x = (Un.un k x₀).x
def frameOf {r : ℕ} (Xx : DataX E r) {X : Data E r} (hX : Xx.toData = X) (x : Frame X.Ψ r) : Frame Xx.Ψ r :=
  cast (congrArg (fun Y : Data E r => Frame Y.Ψ r) hX.symm) x
end Point
def LamPtAt {D : Formalism.BasicNotions.D7} (T : Core D) (j : ℕ) (σ₀ : T.Q.c.F →+* ℂ) : Prop :=
  ∀ (k : (T.U j σ₀).Comp) (Xx : DataX D.host.E D.R.r) (hX : Xx.toData = (T.U j σ₀).X k),
    Xx.Λ = Submodule.span (𝓞 D.host.E) {v | ∃ a ∈ D.host.AA, ∃ u ∈ Xx.L', v = a • u} →
    ∀ (x₀ : ((T.U j σ₀).X k).dom) (lam : Fin D.R.r → Fin D.R.r → D.host.E) (La : ℝ),
      LamBasis Xx La (frameOf Xx hX x₀.1) lam →
      letI := T.Q.H.starRing
      ∃ (o : CMObj (T.Q.Dw j) T.Q.c) (L : LamLetters o) (σ₁ : o.K₁ →+* ℂ) (y : FrPt (T.Q.Xo j) T.Q.c o.K₁)
        (eY : o.xB.P.A.left ⟶ (T.Q.Xo j).univ.t.G.left),
        LamPtClauses (T.U j σ₀) k x₀ La o L σ₁ y eY
def LamPtSt {D : Formalism.BasicNotions.D7} (T : Core D) (j : ℕ) : Prop :=
  LawsCore T → InR D j → LamPtAt T j T.σ₀
end GlobalTheory.IndefiniteRowSideFullHecke.LatticeLetterSources


