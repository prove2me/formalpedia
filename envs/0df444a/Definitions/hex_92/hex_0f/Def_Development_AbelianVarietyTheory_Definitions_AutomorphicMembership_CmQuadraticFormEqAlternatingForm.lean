-- Prove2me | Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:59:22.605312+00:00
-- url     : https://prove2.me/theorems/920f5fea-c9dd-5274-b41f-7de71776dda0
-- title:
--   Cm Quadratic Form Eq Alternating Form
-- statement:
--   Definitions and structural lemmas for Cm Quadratic Form Eq Alternating Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CmQuadraticFormEqAlternatingForm.lean

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_63.Thm_Formalism_L2_Host_isPsi_one
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_fd.hex_be.Thm_GlobalTheory_Mem_Base_FieldsOK_ksLeOm
import Theorems.hex_c1.hex_71.Thm_GlobalTheory_Mem_Base_FieldsOK_listField_le
import Theorems.hex_9c.hex_a1.Thm_GlobalTheory_Mem_Chr_isTwist_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
def duP (P : PreCh) (u : P.Word) : ℝ :=
  (letI := P.H.cmStar; Formalism.HermitianLatticesTheory.mass (StandardLattice.stdForm P.H.E P.R.k) (StandardLattice.stdLat P.H.E P.R.k)) *
    (StandardLattice.idxColLoc (P.H.g 0) P.R.k ^ P.R.f * StandardLattice.idxColLoc (P.H.g 1) P.R.k ^ P.R.f) *
    ∏ τ : Tau P.R, StandardLattice.dimV (fun i : Fin P.R.k => (((P.hcW u τ).u i : ℚ) : ℝ))
def DsP (P : PreCh) : ℝ :=
  (letI := P.H.cmStar; Formalism.HermitianLatticesTheory.mass (StandardLattice.stdForm P.H.E P.R.r) (StandardLattice.stdLat P.H.E P.R.r)) *
    (StandardLattice.idxRowLoc (P.H.g 0) P.R.k P.R.m ^ P.R.f * StandardLattice.idxRowLoc (P.H.g 1) P.R.k P.R.m ^ P.R.f) *
    ∏ τ : Tau P.R, Vol.trueDsig P.R (P.hcW P.u₀ τ)
structure Ctx : Type 1 where
  s : Scale
  C : FC
  cD : ℝ
  ch : ℝ
  P : PreCh
  q1 : ℕ
  a : P.R.A → ℤ
  b : P.R.A → ℤ
  c : P.Word → Fin (P.R.k - 2) → Bool
  std : Std C
  ok : ChOK s C cD ch P q1 a b c
  Lv : LevCh P
  du_eq : ∀ u, (Lv.duStar u : ℝ) = duP P u
  Ds_eq : Lv.Dstar = DsP P
  Gam_eq : Lv.GamP = GamS C s P.R
def Ev (p : Ctx → Prop) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ x0 : ℝ,
      ∀ K : Ctx, K.C = C → K.cD = cD → K.ch = ch → K.s.eps = eps → x0 ≤ K.s.x → p K
def Ctx.Good (K : Ctx) (C5 c6 Cb : ℝ) : Prop := ChGood K.s K.C C5 c6 Cb K.cD K.ch K.P K.a K.b K.c
def EvG (p : Ctx → Prop) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 C5 c6 Cb : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ x0 : ℝ,
      ∀ K : Ctx, K.C = C → K.cD = cD → K.ch = ch → K.s.eps = eps → x0 ≤ K.s.x → K.Good C5 c6 Cb → p K
def Ctx.Over (K : Ctx) (B : Pre) : Prop :=
  ∃ (sp : @Spaces K.P.R K.Lv.host.F K.Lv.host.E _ _ _ _ K.Lv.host.cmStar _) (hT : _) (hY : _) (hA : _) (hV : _) (hz : _),
    B = Pre.ofCh K.P K.Lv sp hT hY hA hV hz ∧ (letI := K.Lv.host.cmStar; DiagSpaces sp)
abbrev Fr (B : Pre) : Type := Chr.HFrame B.host (fun j g => (B.hc g).e j)
def Fr.at (X : Stages) (f : Fr X.B.toPre) : CharFrame X.toD7 :=
  ⟨f.P, f.W, f.mu0, f.eta, f.chiPsi, f.del, f.del', f.isMu0, f.isEta, f.isChi, f.isDel, f.isDel'⟩
def Has (B : Base) (S₀ S₁ S₂ : Finset ℂ) : Prop :=
  (∀ z ∈ S₀, ∃ x ∈ B.Ks, B.embLL x = z) ∧ (∀ z ∈ S₁, ∃ x ∈ B.LL0, B.embLL x = z) ∧ ∀ z ∈ S₂, ∃ x : B.LL, B.embLL x = z
def Has₂ (B : Base) (S₁ S₂ : Finset ℂ) : Prop := (∀ z ∈ S₁, z ∈ B.fixedCoefficientFieldInComplex) ∧ ∀ z ∈ S₂, z ∈ B.LLC
def Enl (B B' : Base) : Prop :=
  B'.toPre = B.toPre ∧ B'.embLL '' (B'.Ks : Set B'.LL) = B.embLL '' (B.Ks : Set B.LL) ∧
    B'.embLL '' (B'.LL0 : Set B'.LL) = B.embLL '' (B.LL0 : Set B.LL) ∧ Set.range B.embLL ⊆ Set.range B'.embLL
def offSet (B : Pre) : Set ℕ :=
  {p | p ∣ 30 * B.host.condN ∨ (∃ i, p = B.host.g i) ∨ p = B.host.pde ∨ p = B.host.pde' ∨ (∃ u, p = B.T u) ∨
    p = DC.q0H B.host ∨ p ∈ B.host.levelPrimes}
structure TwDat (B : Base) where
  pl : Finset ℕ
  Q : B.places.Pl → Finset (HeightOneSpectrum (𝓞 B.host.E))
  k : B.places.Pl → ℕ
  psi : B.places.Pl → HChar B.host.E
  psi_is : ∀ w, IsPsi (H := B.host) (B.places.resChar w) (Q w) (psi w)
  psi_ord : ∀ w, (psi w).OrderDvd (B.places.resChar w ^ k w)
  psi_tw : ∀ w, Chr.IsTwist B.host (offSet B.toPre) (psi w)
  Q_l : ∀ w, ∀ v ∈ Q w, ((B.places.resChar w : ℕ) : 𝓞 B.host.E) ∉ v.asIdeal
  off : ∀ w, B.places.resChar w ∉ pl → psi w = 1 ∧ k w = 0
  conj : ∀ w, psi (B.places.conj w) = psi w ∧ k (B.places.conj w) = k w
def TwDat.xiTw {B : Base} (T : TwDat B) (f : Fr B.toPre) (w : B.places.Pl) : HChar B.host.E :=
  (if B.places.resChar w = B.host.pde then f.del' else f.del) * T.psi w
def TwDat.set {B : Base} (T : TwDat B) (f : Fr B.toPre) : Set (HChar B.host.E) :=
  {1, f.del, f.del'} ∪ Set.range (T.xiTw f)
def TwDat.Avoids {B : Base} (T : TwDat B) (A : ℕ → Finset ℕ) : Prop :=
  ∀ w, ∀ v ∈ T.Q w, Ideal.absNorm v.asIdeal ∉ A (B.places.resChar w)
def large₂ (K : Ctx) (p : ∀ B : Base, Fr B.toPre → TwDat B → Prop) : Prop :=
  ∃ (S₁ : ∀ B : Pre, Fr B → IntermediateField ℚ ℂ → Finset ℂ)
    (P₁ : ∀ B : Pre, Fr B → IntermediateField ℚ ℂ → IntermediateField ℚ ℂ → Finset ℕ)
    (A : ∀ B : Pre, Fr B → IntermediateField ℚ ℂ → IntermediateField ℚ ℂ → ℕ → Finset ℕ)
    (S₂ : ∀ B : Pre, Fr B → IntermediateField ℚ ℂ → IntermediateField ℚ ℂ → Set (HChar B.host.E) → Finset ℂ),
    (∀ B f F, ∀ z ∈ S₁ B f F, IsAlgebraic ℚ z) ∧ (∀ B f F F₀ Ξ, ∀ z ∈ S₂ B f F F₀ Ξ, IsAlgebraic ℚ z) ∧
    ∀ (B : Base) (f : Fr B.toPre) (T : TwDat B), K.Over B.toPre →
      Has₂ B (S₁ B.toPre f B.KsC) (S₂ B.toPre f B.KsC B.fixedCoefficientFieldInComplex (T.set f)) → P₁ B.toPre f B.KsC B.fixedCoefficientFieldInComplex ⊆ T.pl →
      T.Avoids (A B.toPre f B.KsC B.fixedCoefficientFieldInComplex) → p B f T
def LgOn {Δ : Pre → Type} (Sm : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → Prop) (K : Ctx)
    (p : ∀ B : Base, Fr B.toPre → Δ B.toPre → TwDat B → Prop) : Prop :=
  ∃ (S₁ : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → Finset ℂ)
    (P₁ : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → IntermediateField ℚ ℂ → Finset ℕ)
    (A : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → IntermediateField ℚ ℂ → ℕ → Finset ℕ)
    (S₂ : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → IntermediateField ℚ ℂ → Set (HChar B.host.E) → Finset ℂ),
    (∀ B f δ F, ∀ z ∈ S₁ B f δ F, IsAlgebraic ℚ z) ∧ (∀ B f δ F F₀ Ξ, ∀ z ∈ S₂ B f δ F F₀ Ξ, IsAlgebraic ℚ z) ∧
    ∀ (B : Base) (f : Fr B.toPre) (δ : Δ B.toPre) (T : TwDat B), K.Over B.toPre → Sm B.toPre f δ B.KsC →
      Has₂ B (S₁ B.toPre f δ B.KsC) (S₂ B.toPre f δ B.KsC B.fixedCoefficientFieldInComplex (T.set f)) → P₁ B.toPre f δ B.KsC B.fixedCoefficientFieldInComplex ⊆ T.pl →
      T.Avoids (A B.toPre f δ B.KsC B.fixedCoefficientFieldInComplex) → p B f δ T
def RecFld (B : Pre) (f : Fr B) (D : Fld.FieldDat B) (F : IntermediateField ℚ ℂ) : Prop := Fld.listField D f ≤ F ∧ F ≤ D.Om
def JointFld (B : Pre) (_f : Fr B) (_δ : Unit) (F : IntermediateField ℚ ℂ) : Prop :=
  GlobalTheory.FieldSize.Rich B F ∧ ∀ L : ℝ, GlobalTheory.FieldSize.HostSz B.host L → GlobalTheory.FieldSize.Sz F (GlobalTheory.FieldSize.poR B.R L) (GlobalTheory.FieldSize.poR B.R L)
def LgRec (K : Ctx) (p : ∀ B : Base, Fr B.toPre → Fld.FieldDat B.toPre → TwDat B → Prop) : Prop := LgOn RecFld K p
def LgJoint (K : Ctx) (p : ∀ B : Base, Fr B.toPre → TwDat B → Prop) : Prop := LgOn JointFld K fun B f _ T => p B f T
def EvLgOn {Δ : Pre → Type} (Sm : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → Prop)
    (p : Ctx → ∀ B : Base, Fr B.toPre → Δ B.toPre → TwDat B → Prop) : Prop := Ev fun K => LgOn Sm K (p K)
def EvLg (p : Ctx → ∀ B : Base, Fr B.toPre → TwDat B → Prop) : Prop := Ev fun K => large₂ K (p K)
def EvLgOnG {Δ : Pre → Type} (Sm : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → Prop)
    (p : Ctx → ∀ B : Base, Fr B.toPre → Δ B.toPre → TwDat B → Prop) : Prop := EvG fun K => LgOn Sm K (p K)
def EvLgG (p : Ctx → ∀ B : Base, Fr B.toPre → TwDat B → Prop) : Prop := EvG fun K => large₂ K (p K)
structure MuIs (X : Stages) (f : Fr X.B.toPre) (T : TwDat X.B) (xi : X.C.Tup → HChar X.B.host.E) : Prop where
  inj : Function.Injective xi
  range : Set.range xi = T.set f
  mu0 : xi X.C.mu0 = 1
  star : xi X.C.muStar = f.del
  star' : xi X.C.muStar' = f.del'
  tw : ∀ w, xi (X.W.muTw w) = T.xiTw f w
  on : ∀ w, X.B.places.resChar w ∈ T.pl → X.W.muAt w = X.W.muTw w
  off : ∀ w, X.B.places.resChar w ∉ T.pl → X.W.muAt w = X.C.mu0
def RecExL (QL : ∀ D : D7, Lay D → Prop) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ cs x0 : ℝ, 0 < cs ∧
      ∀ (s : Scale) (P : PreCh) (q1 : ℕ) (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool),
        s.eps = eps → x0 ≤ s.x → ChOK s C cD ch P q1 a b c →
        ∃ (du : P.Word → ℕ) (Ds : ℝ), (∀ u, 0 < du u) ∧ 0 < Ds ∧
          (∀ u, cs * P.R.m * s.L ≤ Real.log ((Ds / du u) ^ ((1 : ℝ) / (P.R.f * P.R.k)) *
            GamS C s P.R ^ (-(2 : ℝ) / (P.R.f * P.R.k)))) ∧
          ∀ Lv : LevCh P, Lv.duStar = du → Lv.Dstar = Ds → Lv.GamP = GamS C s P.R →
            ∃ (D : D7) (Y : Lay D), Over D P Lv ∧ RecOK s C cD D ∧ LedOK s C cD ch Y a b ∧ LocalQuadraticParts.TWAt D Y.nch Y.xd ∧ QL D Y
def RecAt (QL : ∀ D : D7, Lay D → Prop) : Prop :=
  Ev fun K => ∃ (D : D7) (Y : Lay D), Over D K.P K.Lv ∧ RecOK K.s K.C K.cD D ∧ LedOK K.s K.C K.cD K.ch Y K.a K.b ∧
    LocalQuadraticParts.TWAt D Y.nch Y.xd ∧ QL D Y
abbrev LayProp : Type 1 :=
  ∀ (_ : Scale) (_ : FC) (_ _ : ℝ) (P : PreCh) (_ _ : P.R.A → ℤ) (D : D7), Lay D → Prop
def RecExG (QL : LayProp) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 C5 c6 Cb : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ cs x0 : ℝ, 0 < cs ∧
      ∀ (s : Scale) (P : PreCh) (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool),
        s.eps = eps → x0 ≤ s.x → ChGood s C C5 c6 Cb cD ch P a b c →
        ∃ (du : P.Word → ℕ) (Ds : ℝ), (∀ u, 0 < du u) ∧ 0 < Ds ∧
          (∀ u, cs * P.R.m * s.L ≤ Real.log ((Ds / du u) ^ ((1 : ℝ) / (P.R.f * P.R.k)) *
            GamS C s P.R ^ (-(2 : ℝ) / (P.R.f * P.R.k)))) ∧
          ∀ Lv : LevCh P, Lv.duStar = du → Lv.Dstar = Ds → Lv.GamP = GamS C s P.R →
            ∃ (D : D7) (Y : Lay D), Over D P Lv ∧ RecOK s C cD D ∧ LedOK s C cD ch Y a b ∧ LocalQuadraticParts.TWAt D Y.nch Y.xd ∧
              QL s C cD ch P a b D Y
def RecAtG (QL : ∀ (_ : Ctx) (D : D7), Lay D → Prop) : Prop :=
  EvG fun K => ∃ (D : D7) (Y : Lay D), Over D K.P K.Lv ∧ RecOK K.s K.C K.cD D ∧ LedOK K.s K.C K.cD K.ch Y K.a K.b ∧
    LocalQuadraticParts.TWAt D Y.nch Y.xd ∧ QL K D Y
def LayProp.at (QL : LayProp) (K : Ctx) : ∀ D : D7, Lay D → Prop := QL K.s K.C K.cD K.ch K.P K.a K.b
def AtLed (QO : ∀ D : D7, Obj D → Prop) : LayProp := fun s C cD ch _ a b _ Y =>
  ∀ p : LedPart C Y, p.L.sc = s → WtEq p.L a b → Val C cD ch p.L → CanonInst p.ta.Gx → QO p.pt.D (Obj.ofPt p.pt)
def TwDat.untw (B : Base) (pl : Finset ℕ) : TwDat B where
  pl := pl
  Q _ := ∅
  k _ := 0
  psi _ := 1
  psi_is _ := isPsi_one _
  psi_ord _ := one_pow _
  psi_tw _ := Chr.isTwist_one _ _
  Q_l _ _ h := absurd h (Finset.notMem_empty _)
  off _ _ := ⟨rfl, rfl⟩
  conj _ := ⟨rfl, rfl⟩
section Filter
variable {Δ : Pre → Type} {Sm : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → Prop} {K : Ctx}
end Filter
section Good
end Good
example (K : Ctx) (D : D7) (Y : Lay D) : (AtLed fun _ O => O.L.sc = K.s).at K D Y := fun _ h _ _ _ => h
example (B : Pre) : Fr B = Fld.Chars B := rfl
example (B : Base) (D : Fld.FieldDat B.toPre) (f : Fr B.toPre) (c M : ℕ) (h : B.FieldsOK D f c M) : RecFld B.toPre f D B.KsC :=
  ⟨h.listField_le, h.ksLeOm⟩
example (B : Base) (f : Fr B.toPre) (T : TwDat B) : (1 : HChar B.host.E) ∈ T.set f := Or.inl (Or.inl rfl)
end GlobalTheory.Mem.Top
end


