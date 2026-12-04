-- Prove2me | Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:23:18.645011+00:00
-- url     : https://prove2.me/theorems/519a37c6-7a26-5166-89b2-4de89135c5d7
-- title:
--   Brg Std R
-- statement:
--   Definitions and structural lemmas for Brg Std R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/BrgStdR.lean

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_6e.hex_94.Def_Formalism_LocalToGlobal_Columns_RowFormsAdelic
import Definitions.hex_06.hex_55.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_InitialDataUntwistedOfModelChoice
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped TensorProduct
namespace GlobalTheory.Mem.R3
def MatEq {A : Type} [CommRing A] {a b : ℕ} (x : GL (Fin a) A) (y : GL (Fin b) A) : Prop :=
  a = b ∧ ∀ (i j : Fin a) (i' j' : Fin b), (i : ℕ) = i' → (j : ℕ) = j' → x.1 i j = y.1 i' j'
section Gen
variable {X : Fields} {n : ℕ} [NeZero n] {a : ℕ} {H Γ W : Type} [AddCommGroup W] [Module ℂ W] (σ : X.K →+* ℂ)
  (mat : H → GL (Fin a) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) (rat : Γ → GL (Fin a) X.E → Prop) (ρ : Γ → W → W)
def StdSide {ι : Type} (lam : X.Tau → DomWeight n) (rho : GL (Fin n) X.E →* Module.End X.K (VV X.K lam))
    (SG : ι → Finset (Pl X.E)) (Fm : ι → Type) (val : ∀ t, Fm t → DecoSet X.E n ∅ (SG t) → VV X.K lam)
    (ad : ∀ t, Fm t → H → W) : Prop :=
  ∃ c : VV X.K lam →ₛₗ[σ] W,
    (∀ γ γE g, rat γ γE → MatEq γE g → ∀ v, c (rho g v) = ρ γ (c v)) ∧
    (∀ (hc : CMData X.F X.E) t (φ : Fm t) (h : H) (x : Formalism.L2.Col.UAd hc n), MatEq (mat h) (x : GL (Fin n) _) →
      ad t φ h = c (val t φ (decoPt hc n ∅ (SG t) (QuotientGroup.mk x)))) ∧
    (LinearIndependent ℂ fun i => c (bVV X.K lam i)) ∧
    ∃ hc : CMData X.F X.E, ∀ h : H, ∃ x : Formalism.L2.Col.UAd hc n, MatEq (mat h) (x : GL (Fin n) _)
end Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def matIn {D : D7} (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (h : Bridge.Gf V) : GL (Fin V.rank) (Lev.EAf D) :=
  Formalism.UG.bc (swapAE D) (h : GL (Fin V.rank) _) * β
variable (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px) (hX : X.B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc X.B px → X.B.LL))
  (tr : TrI X.B px)
set_option maxHeartbeats 2000000 in

def BrgStdR (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (cX : CoefA X.toD7.sp.X')
    (jR : ∀ t, (famR X I hX U Xg tr).A.fam.amb.FR t → Bridge.Gf X.toD7.sp.X' → cX.W) : Prop :=
  StdSide (X := X.B.fields) (n := X.B.R.N X.B.R.m - 1) (a := X.toD7.sp.X'.rank) (H := Bridge.Gf X.toD7.sp.X') (Γ := GQ X.toD7.sp.X')
    (W := cX.W) ((X.B.embLL)) ((matIn X.toD7.sp.X' L.βX)) ((Bridge.IsRatMat X.toD7.sp.X'))
    (fun γ v => cX.coef.ρ γ v) (ι := TupU I U) X.B.wts.sgTrue (rhoV X.B.fields.emb X.B.wts.sgTrue)
    (fun t => rowSG (X.B.primes px) I.sel t.1)
    (fun t => PLift (mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).Ok ×
      (mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).EqFun)
    (fun _ φ => φ.2.1)
    fun t φ => jR t ((by with_unfolding_all exact ((mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).res φ.1.down φ.2 :)))
set_option maxHeartbeats 2000000 in

def BrgStdV (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (i : Fin X.toD7.R.m) (cV : CoefA (Vc X.toD7 i))
    (jL : ∀ t, (famR X I hX U Xg tr).A.fam.amb.FL i t → Bridge.Gf (Vc X.toD7 i) → cV.W) : Prop :=
  StdSide (X := X.B.fields) (n := X.B.R.nV) (a := (Vc X.toD7 i).rank) (H := Bridge.Gf (Vc X.toD7 i)) (Γ := GQ (Vc X.toD7 i))
    (W := cV.W) ((X.B.embLL)) ((matIn (Vc X.toD7 i) (L.βV i))) ((Bridge.IsRatMat (Vc X.toD7 i)))
    (fun γ v => cV.coef.ρ γ v) (ι := TupU I U) (X.B.wts.lamV ((i : ℕ) + 1)) (rhoVr X.B.fields.emb (X.B.wts.lamV ((i : ℕ) + 1)))
    (fun t => rowSG (X.B.primes px) I.sel t.1)
    (fun t => PLift (mtKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1 ((i : ℕ) + 1)).Ok ×
      (mtKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1 ((i : ℕ) + 1)).EqFun)
    (fun _ φ => φ.2.1)
    fun t φ => jL t ((by with_unfolding_all exact ((mtKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1 ((i : ℕ) + 1)).res φ.1.down φ.2 :)))
def BrgStd {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks X.toD7.what₂.LL] (R : RealDat X.toD7 (famR X I hX U Xg tr).A Ks) : Prop :=
  BrgStdR X I hX U Xg tr R.toLevCh R.cX (fun t φ => R.B.jR t φ) ∧
    ∀ i, BrgStdV X I hX U Xg tr R.toLevCh i (R.cV i) fun t φ => R.B.jL i t φ
variable {X I hX} in

def Dat.Std {T : Top.TwDat X.B} {Wt : Set X.B.places.Pl} (z : Dat X I hX T Wt) : Prop :=
  BrgStd X I hX (usedOf I T Wt) z.Xg z.tr z.R.toRealDat
end GlobalTheory.Mem.R3
end


