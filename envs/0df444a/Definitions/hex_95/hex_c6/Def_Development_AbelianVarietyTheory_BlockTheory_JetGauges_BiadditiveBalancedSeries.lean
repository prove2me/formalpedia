-- Prove2me | Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
-- name    : Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:02:09.759788+00:00
-- url     : https://prove2.me/theorems/95c6784a-921c-5d6b-bd98-d6e0f8a41fbf
-- title:
--   Biadditive Balanced Series
-- statement:
--   Definitions and structural lemmas for Biadditive Balanced Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BiadditiveBalancedSeries.lean

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Theorems.hex_ee.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_C
import Theorems.hex_96.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Germ_ev_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
namespace GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
section Frames
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
structure IsBiaddBalanced (g : PS k 2 d) : Prop where
  ax0 : ev (n := 1) ![0, pt k d 0] g = 0
  ax1 : ev (n := 1) ![pt k d 0, 0] g = 0
  add1 : FB.toK k B.ph1 = FB.expS k (ev (n := 3) ![pt k d 0, pt k d 2] g +
    ev (n := 3) ![pt k d 1, pt k d 2] g -
    ev (n := 3) ![addOf (B.FK k) (pt k d 0) (pt k d 1), pt k d 2] g)
  add2 : FB.toK k B.ph2 = FB.expS k (ev (n := 3) ![pt k d 0, pt k d 1] g +
    ev (n := 3) ![pt k d 0, pt k d 2] g -
    ev (n := 3) ![pt k d 0, addOf (B.FK k) (pt k d 1) (pt k d 2)] g)
  bal : ∀ a : O, FB.toK k (B.ad a) =
    FB.expS k (ev (n := 2) ![comp1 (B.actK k a) (pt k d 0), pt k d 1] g -
      ev (n := 2) ![pt k d 0, comp1 (B.actK k (star a)) (pt k d 1)] g)
end Frames
section Inhabitant
variable {O : Type} [CommRing O] [StarRing O] {k : Type} [Field k] [CharZero k] {d n : ℕ}
omit [CharZero k] in
theorem cc_pt (j : Fin n) (i : Fin d) : constantCoeff (pt k d j i) = 0 := by simp [pt]
omit [CharZero k] in
theorem addOf_addLaw (a b : Pt k n d) (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) : addOf (addLaw k d).F a b = a + b := by
  have h : ∀ (l : Fin 2) (m : Fin d), constantCoeff ((![a, b] : Fin 2 → Pt k n d) l m) = 0 := by
    intro l m; fin_cases l; exacts [ha m, hb m]
  funext i
  show ev ![a, b] (X ((0 : Fin 2), i) + X ((1 : Fin 2), i) : PS k 2 d) = _
  rw [ev_add _ h, ev_X _ h, ev_X _ h]
  rfl
def diagAct (ty : Fin d → (O →+* k)) (a : O) : Pt k 1 d := fun i => C (ty i a) * X ((0 : Fin 1), i)
omit [CharZero k] [StarRing O] in
theorem comp_diagonalAction (ty : Fin d → (O →+* k)) (a : O) (b : Pt k n d)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    comp1 (diagAct ty a) b = fun i => C (ty i a) * b i := by
  have h : ∀ (l : Fin 1) (m : Fin d), constantCoeff ((![b] : Fin 1 → Pt k n d) l m) = 0 := by
    intro l m; fin_cases l; exact hb m
  funext i
  show ev ![b] (C (ty i a) * X ((0 : Fin 1), i) : PS k 1 d) = _
  rw [ev_mul _ h, ev_C, ev_X _ h]
  rfl
def diagOAct (ty : Fin d → (O →+* k)) : OAct O (addLaw k d) where
  act := diagAct ty
  const a i := by simp [diagAct]
  hom a := by
    show comp1 (diagAct ty a) (addOf (addLaw k d).F (pt k d 0) (pt k d 1)) =
      addOf (addLaw k d).F (comp1 (diagAct ty a) (pt k d 0)) (comp1 (diagAct ty a) (pt k d 1))
    rw [addOf_addLaw _ _ (cc_pt 0) (cc_pt 1), comp_diagonalAction _ _ _ (fun i => by simp [pt]),
      comp_diagonalAction _ _ _ (cc_pt 0), comp_diagonalAction _ _ _ (cc_pt 1),
      addOf_addLaw _ _ (fun i => by simp [pt]) (fun i => by simp [pt])]
    funext i
    simp [mul_add]
  add_act a b := by
    show diagAct ty (a + b) = addOf (addLaw k d).F (diagAct ty a) (diagAct ty b)
    rw [addOf_addLaw _ _ (fun i => by simp [diagAct]) (fun i => by simp [diagAct])]
    funext i
    simp [diagAct, add_mul]
  mul_act a b := by
    rw [comp_diagonalAction _ _ _ (fun i => by simp [diagAct])]
    funext i
    simp [diagAct, mul_assoc]
  one_act := by
    funext i
    simp [diagAct, pt]
end Inhabitant
section Columns
variable {k : Type} [CommRing k] {d n : ℕ}
def Dcol (F : Fin d → PS k 2 d) (u : Fin d → k) (b : Fin n) (f : PS k n d) : PS k n d :=
  ∑ j : Fin d, (∑ i : Fin d, C (u i) *
      ev (n := n) ![pt k d b, 0] (pderiv k ((1 : Fin 2), i) (F j))) * pderiv k (b, j) f
def DpolyCol (F : Fin d → PS k 2 d) {ι : Type} [Fintype ι] (u : ι → Fin d → k)
    (P : MvPolynomial (ι × Fin n) k) (f : PS k n d) : PS k n d :=
  ∑ m ∈ P.support, C (P.coeff m) *
    (Finset.univ : Finset (ι × Fin n)).toList.foldr
      (fun p g => (Dcol F (u p.1) p.2)^[m p] g) f
end Columns
section Value
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
def colSum (g : PS k 2 d) (w0 : O) (n : ℕ) : PS k n d :=
  ∑ b : Fin n, ev (n := n) ![pt k d b, comp1 (B.actK k w0) (pt k d b)] g
def frameVal (g : PS k 2 d) (w0 : O) (N : ℕ) {n : ℕ} (f : PS k n d) {ι : Type} [Fintype ι]
    (u : ι → Fin d → k) (P : MvPolynomial (ι × Fin n) k) : k :=
  constantCoeff (DpolyCol (B.FK k) u P (f * FB.expS k ((N : k) • colSum B k g w0 n)))
end Value
section Types
variable {E : Type} [Field E] [NumberField E]
variable {k : Type} [Field k]
def conjEmb [IsCMField E] (τ : E →+* k) : E →+* k :=
  τ.comp (IsCMField.complexConj E : E ≃ₐ[maximalRealSubfield E] E).toRingEquiv.toRingHom
def lieEig [StarRing (𝓞 E)] {R : Type} [CommRing R] [Algebra R k] {d : ℕ}
    (B : FB R d (𝓞 E)) (τ : E →+* k) : Submodule k (Fin d → k) where
  carrier := {v | ∀ a : 𝓞 E, (dAct k B a).mulVec v = τ (a : E) • v}
  add_mem' := by
    intro v w hv hw a
    rw [Matrix.mulVec_add, hv a, hw a, smul_add]
  zero_mem' := by
    intro a
    rw [Matrix.mulVec_zero, smul_zero]
  smul_mem' := by
    intro c v hv a
    rw [Matrix.mulVec_smul, hv a, smul_comm]
def IsHarmonic [IsCMField E] (r : (E →+* k) → ℕ) {n : ℕ}
    (P : MvPolynomial ((Σ τ : E →+* k, Fin (r τ)) × Fin n) k) : Prop :=
  ∀ (τ : E →+* k) (i : Fin (r τ)) (i' : Fin (r (conjEmb τ))),
    ∑ b : Fin n, MvPolynomial.pderiv ((⟨τ, i⟩ : Σ τ : E →+* k, Fin (r τ)), b)
      (MvPolynomial.pderiv ((⟨conjEmb τ, i'⟩ : Σ τ : E →+* k, Fin (r τ)), b) P) = 0
end Types
def BiaddBalancedValue : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)],
    (∀ a : 𝓞 E, ((star a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) →
    ∀ (k : Type) [Field k] [CharZero k],
    Nat.card (E →+* k) = Module.finrank ℚ E →
    ∀ (R : Type) [CommRing R] [Algebra R k] (d : ℕ) (B : FB R d (𝓞 E))
      (w0 : 𝓞 E), w0 + star w0 = 1 →
    ∀ (r : (E →+* k) → ℕ) (u : ∀ τ : E →+* k, Module.Basis (Fin (r τ)) k (lieEig B τ))
      (n N : ℕ) (P : MvPolynomial ((Σ τ : E →+* k, Fin (r τ)) × Fin n) k),
    IsHarmonic r P →
    ∀ (f : PS k n d) (hc g : PS k 2 d), B.IsCanonGauge k hc → IsBiaddBalanced B k g →
      frameVal B k g w0 N f (fun l : Σ τ : E →+* k, Fin (r τ) => (u l.1 l.2 : Fin d → k)) P =
        frameVal B k hc w0 N f (fun l : Σ τ : E →+* k, Fin (r τ) => (u l.1 l.2 : Fin d → k)) P
end GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries


